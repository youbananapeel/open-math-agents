import OMAReductions.R_mo_243771_R2_H2_R1_H2_R1
import Mathlib

/-!
Prime remainders after omitting one common factor.

For even i, Wilson reflection gives R(i) R(p-i) ≡ i (mod p). These are
distinct integer products below p². Rankin's trick bounds the number with
all factors below 4^k. Pick a large prime factor in each surviving pair
and group the resulting remainders by their cofactor b. The same b occurs
at many different indices m > b, so it can be removed from each m!.

The Wilson reflection identity is also used in mo-243771.R2.H2.R1.H1.
The finite Euler product and primorial bound are from Mathlib.
-/
namespace OneDeletion
open Finset

def R (p i : ℕ) := i.factorial % p

lemma wilson_pair {p : ℕ} [Fact p.Prime] (k : ℕ) (hk : k < p) :
    (k.factorial : ZMod p) * ((p-1-k).factorial : ZMod p) = (-1)^(k+1) := by
  induction k with
  | zero => simp [ZMod.wilsons_lemma]
  | succ k ih =>
    specialize ih (by omega)
    have he : (↑(p-1-(k+1)+1 : ℕ) : ZMod p) = -(↑(k+1 : ℕ)) := by
      rw [eq_neg_iff_add_eq_zero,← Nat.cast_add,
        show p-1-(k+1)+1+(k+1)=p by omega,ZMod.natCast_self]
    rw [show p-1-k=p-1-(k+1)+1 by omega,Nat.factorial_succ,Nat.cast_mul,he] at ih
    rw [Nat.factorial_succ,Nat.cast_mul,pow_succ _ (k+1)]
    linear_combination -ih

section
variable {p i : ℕ}

lemma rem_pos (hp : p.Prime) (hi : i < p) : R p i ≠ 0 := by
  intro hz
  exact hi.not_ge (hp.dvd_factorial.mp (Nat.dvd_of_mod_eq_zero hz))

variable [hp : Fact p.Prime]

/-- The paired integer product is a positive lift of its even index. -/
theorem residue (hi : 0 < i) (hip : i < p) (he : i%2=0) :
    (R p i * R p (p-i)) % p = i := by
  have hw := wilson_pair (p:=p) (i-1) (by omega)
  rw [show p-1-(i-1)=p-i by omega,show i-1+1=i by omega,
    (Nat.even_iff.mpr he).neg_one_pow] at hw
  have hf : i.factorial = i*(i-1).factorial := by
    simpa only [show i-1+1=i by omega] using Nat.factorial_succ (i-1)
  have hx : R p i * R p (p-i) ≡ i [MOD p] := by
    unfold R
    rw [← ZMod.natCast_eq_natCast_iff,Nat.cast_mul,ZMod.natCast_mod,ZMod.natCast_mod,
      hf,Nat.cast_mul,mul_assoc,hw,mul_one]
  exact Eq.trans hx (Nat.mod_eq_of_lt hip)

end

theorem smooth_bound {N y : ℕ} {a : ℝ} (ha : a < 0)
    {I : Finset ℕ} (f : ℕ → ℕ) (hi : Set.InjOn f ↑I)
    (hb : ∀ j ∈ I, f j ≤ N ∧ f j ∈ Nat.smoothNumbers y) :
    (I.card : ℝ) * (N:ℝ)^a ≤ ∏ q ∈ y.primesBelow, (1 - (q:ℝ)^a)⁻¹ := by
  classical
  let w : ℕ →* ℝ := {
    toFun := fun n => (n:ℝ)^a
    map_one' := by simp
    map_mul' := fun x y => by
      rw [Nat.cast_mul,Real.mul_rpow (by positivity) (by positivity)] }
  have hq {q : ℕ} (hp : q.Prime) : ‖w q‖ < 1 := by
    change ‖(q:ℝ)^a‖ < 1
    rw [Real.norm_of_nonneg (by positivity)]
    exact Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast hp.one_lt) ha
  obtain ⟨_,hs⟩ := EulerProduct.summable_and_hasSum_smoothNumbers_prod_primesBelow_geometric hq y
  let g : I → Nat.smoothNumbers y := fun j => ⟨f j, (hb j j.property).2⟩
  have hg : Function.Injective g := by
    intro i j he
    exact Subtype.ext (hi i.property j.property (congrArg Subtype.val he))
  let J := I.attach.image g
  have hc : J.card = I.card := (card_image_of_injective _ hg).trans card_attach
  calc
    _ = ∑ _j ∈ J, (N:ℝ)^a := by rw [sum_const,nsmul_eq_mul,hc]
    _ ≤ ∑ j ∈ J, w j := by
      apply sum_le_sum
      intro j hj
      obtain ⟨i,_,rfl⟩ := mem_image.mp hj
      have h := hb i i.property
      have hpos := Nat.pos_of_ne_zero (Nat.ne_zero_of_mem_smoothNumbers h.2)
      change _ ≤ (f i : ℝ)^a
      exact Real.rpow_le_rpow_of_nonpos (by exact_mod_cast hpos) (by exact_mod_cast h.1) ha.le
    _ ≤ ∑' j : Nat.smoothNumbers y, w j := by
      apply hs.summable.sum_le_tsum
      intro j _
      change 0 ≤ (j.val:ℝ)^a
      positivity
    _ = _ := hs.tsum_eq

private def block (k : ℕ) :=
  Nat.primesBelow (4^(k+1)) \ Nat.primesBelow (4^k)

private lemma block_card (k : ℕ) : k * (block k).card ≤ 4^(k+1) := by
  have hb {q : ℕ} (hq : q ∈ block k) : 4^k ≤ q ∧ q ∈ Nat.primesLE (4^(k+1)) := by
    obtain ⟨ha,hn⟩ := mem_sdiff.mp hq
    obtain ⟨h,hr⟩ := Nat.mem_primesBelow.mp ha
    exact ⟨le_of_not_gt (fun hl => hn (Nat.mem_primesBelow.mpr ⟨hl,hr⟩)),
      Nat.mem_primesLE.mpr ⟨h.le,hr⟩⟩
  apply (Nat.pow_le_pow_iff_right (by decide : 1 < 4)).mp
  calc
    _ = ∏ _q ∈ block k, 4^k := by rw [prod_const,pow_mul]
    _ ≤ ∏ q ∈ block k, q := prod_le_prod' (fun _ hq => (hb hq).1)
    _ ≤ primorial (4^(k+1)) := by
      rw [primorial_eq_prod_primesLE]
      exact prod_le_prod_of_subset_of_one_le (fun _ hq => (hb hq).2) (fun _ _ => Nat.zero_le _)
        (fun _ hq _ => (Nat.mem_primesLE.mp hq).2.pos)
    _ ≤ _ := primorial_le_four_pow _

private lemma sqrt_weight {k : ℕ} (hk : 2 ≤ k) :
    (k:ℝ) * ∑ q ∈ Nat.primesBelow (4^k), (Real.sqrt q)⁻¹ ≤ 12 * (2:ℝ)^k := by
  induction k, hk using Nat.le_induction with
  | base =>
    have h : ∑ q ∈ Nat.primesBelow (4^2), (Real.sqrt q)⁻¹ ≤ (4:ℝ)^2 := by
      calc
        _ ≤ ∑ _q ∈ Nat.primesBelow (4^2), (1:ℝ) := by
          apply sum_le_sum
          intro q hq
          have h : (1:ℝ) ≤ q := by exact_mod_cast (Nat.mem_primesBelow.mp hq).2.pos
          exact inv_le_one_of_one_le₀ (by simpa using Real.sqrt_le_sqrt h)
        _ ≤ _ := by
          rw [sum_const,nsmul_eq_mul,mul_one]
          have hs : Nat.primesBelow (4^2) ⊆ range (4^2) :=
            fun _ hq => mem_range.mpr (Nat.mem_primesBelow.mp hq).1
          exact_mod_cast (card_le_card hs).trans_eq (card_range _)
    push_cast
    linarith
  | @succ k hk ih =>
    have hs : Nat.primesBelow (4^k) ⊆ Nat.primesBelow (4^(k+1)) :=
      Nat.primesBelow_mono (Nat.pow_le_pow_right (by decide) (by omega))
    have he : (k:ℝ) * ∑ q ∈ block k, (Real.sqrt q)⁻¹ ≤ 4 * (2:ℝ)^k := by
      calc
        _ ≤ (k:ℝ) * ∑ _q ∈ block k, ((2:ℝ)^k)⁻¹ := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          apply sum_le_sum
          intro q hq
          obtain ⟨h,hn⟩ := mem_sdiff.mp hq
          have hp := (Nat.mem_primesBelow.mp h).2
          have h' : (4:ℝ)^k ≤ q := by
            exact_mod_cast le_of_not_gt (fun hl => hn (Nat.mem_primesBelow.mpr ⟨hl,hp⟩))
          have h1 := Real.sqrt_le_sqrt h'
          rw [show (4:ℝ)^k = (2^k)^2 by rw [← pow_mul,mul_comm, pow_mul]; norm_num,
            Real.sqrt_sq (by positivity)] at h1
          simpa only [one_div] using one_div_le_one_div_of_le (by positivity) h1
        _ ≤ _ := by
          rw [sum_const,nsmul_eq_mul,← mul_assoc,← div_eq_mul_inv,div_le_iff₀ (by positivity)]
          have h : (k:ℝ) * (block k).card ≤ 4^(k+1) := by exact_mod_cast block_card k
          apply h.trans_eq
          rw [pow_succ,show (4:ℝ)^k = (2^k)^2 by rw [← pow_mul,mul_comm,pow_mul]; norm_num]
          ring
    have hsub := sum_sdiff (f:=fun q : ℕ => (Real.sqrt q)⁻¹) hs
    rw [← hsub,Nat.cast_succ,pow_succ (2:ℝ) k]
    change _ * ((∑ q ∈ block k, (Real.sqrt q)⁻¹) + _) ≤ _
    have hk' : (2:ℝ) ≤ k := by exact_mod_cast hk
    have hp : (0:ℝ) ≤ (∑ q ∈ block k, (Real.sqrt q)⁻¹) +
        ∑ q ∈ Nat.primesBelow (4^k), (Real.sqrt q)⁻¹ := by positivity
    linarith [mul_nonneg (sub_nonneg.mpr hk') hp]

private noncomputable def exponent (k : ℕ) : ℝ := -(1/2) + 1 / (2*k)

private lemma exponent_le {k : ℕ} (hk : 2 ≤ k) : exponent k ≤ -(1/4) := by
  have h : (2:ℝ) ≤ k := by exact_mod_cast hk
  unfold exponent
  have h' := one_div_le_one_div_of_le (by norm_num : (0:ℝ)<4)
    (show (4:ℝ) ≤ 2*k by linarith)
  linarith

private lemma factor_estimate {k q : ℕ} (hk : 2 ≤ k) (hq : q ∈ Nat.primesBelow (4^k)) :
    0 < 1 - (q:ℝ)^exponent k ∧
    Real.log (1 - (q:ℝ)^exponent k)⁻¹ ≤ 14 * (Real.sqrt q)⁻¹ := by
  obtain ⟨hu,hp⟩ := Nat.mem_primesBelow.mp hq
  have hl : (2:ℝ) ≤ q := by exact_mod_cast hp.two_le
  have hq0 : 0 < (q:ℝ) := by linarith
  let x := (q:ℝ)^exponent k
  have hx : 0 < x := by unfold x; positivity
  have hb : x ≤ 6/7 := by
    have h : x^4 ≤ (2:ℝ)⁻¹ := by
      unfold x
      rw [← Real.rpow_mul_natCast hq0.le]
      calc
        _ ≤ (q:ℝ)^(-(1:ℝ)) := Real.rpow_le_rpow_of_exponent_le (by linarith)
          (by push_cast; linarith [exponent_le hk])
        _ ≤ _ := by rw [Real.rpow_neg_one]; exact inv_anti₀ (by norm_num) hl
    by_contra! hn
    have := pow_lt_pow_left₀ hn (by norm_num) (by decide : 4 ≠ 0)
    linarith
  have h1 : 0 < 1-x := by linarith
  have hk0 : (0:ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hc : x ≤ (Real.sqrt q)⁻¹ * 2 := by
    unfold x exponent
    rw [Real.rpow_add hq0,Real.rpow_neg hq0.le,Real.sqrt_eq_rpow]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    calc
      _ ≤ ((2:ℝ)^(2*k : ℕ))^(1/(2*(k:ℝ))) := by
        apply Real.rpow_le_rpow hq0.le _ (by positivity)
        rw [pow_mul]
        norm_num
        exact_mod_cast hu.le
      _ = 2 := by
        rw [← Real.rpow_natCast_mul (by norm_num : (0:ℝ)≤2)]
        push_cast
        rw [show 2*(k:ℝ)*(1/(2*(k:ℝ))) = 1 by field_simp,Real.rpow_one]
  refine ⟨h1,?_⟩
  apply (Real.log_le_sub_one_of_pos (inv_pos.mpr h1)).trans
  have hh : (1-x)⁻¹ ≤ 7*x + 1 := by
    rw [← one_div,div_le_iff₀ h1]
    nlinarith
  linarith

private lemma log_product {k : ℕ} (hk : 2 ≤ k) :
    (k:ℝ) * Real.log (∏ q ∈ Nat.primesBelow (4^k), (1 - (q:ℝ)^exponent k)⁻¹) ≤
      168 * (2:ℝ)^k := by
  rw [Real.log_prod (fun _ hq => (inv_pos.mpr (factor_estimate hk hq).1).ne')]
  have h := sum_le_sum (s:=Nat.primesBelow (4^k)) (fun _ hq => (factor_estimate hk hq).2)
  rw [← mul_sum] at h
  linarith [mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α:=ℝ) k),sqrt_weight hk]

/-- If a set of distinct positive integers below p² only uses primes
    below 4^k, then its size is less than p/D at this explicit threshold. -/
theorem smooth_sparse {k p D : ℕ} (hk : 2 ≤ k) (hp : 0 < p) (hd : 0 < D)
    (hl : 168 * (2:ℝ)^k + (k:ℝ) * Real.log D < Real.log p)
    {I : Finset ℕ} (f : ℕ → ℕ) (hi : Set.InjOn f ↑I)
    (hb : ∀ j ∈ I, f j ≤ p^2 ∧ f j ∈ Nat.smoothNumbers (4^k)) :
    D * I.card < p := by
  by_contra! hn
  have hi' : 0 < I.card := Nat.pos_of_ne_zero fun h => by rw [h,mul_zero] at hn; omega
  have hk' : (0:ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have ha : exponent k < 0 := by linarith [exponent_le hk]
  have hbound := smooth_bound ha f hi hb
  have hh := Real.log_le_log (by positivity) hbound
  rw [Real.log_mul (by positivity) (by positivity),Real.log_rpow (by positivity),
    Nat.cast_pow,Real.log_pow] at hh
  have hu := mul_le_mul_of_nonneg_left hh hk'.le
  have h2 := hu.trans (log_product hk)
  have h3 := Real.log_le_log (by positivity : (0:ℝ)<p)
    (show (p:ℝ) ≤ (D:ℝ)*I.card by exact_mod_cast hn)
  rw [Real.log_mul (by positivity) (by positivity)] at h3
  have h4 : (k:ℝ)*(Real.log I.card + exponent k * (↑(2:ℕ) * Real.log p)) =
      (k:ℝ)*Real.log I.card - k*Real.log p + Real.log p := by
    unfold exponent
    push_cast
    field_simp
    ring
  rw [h4] at h2
  linarith [mul_le_mul_of_nonneg_left h3 hk'.le]

def pairValue (p j : ℕ) := R p (2*j+4) * R p (p-(2*j+4))

def smoothPairs (p k : ℕ) := (range ((p-5)/2)).filter fun j =>
  pairValue p j ∈ Nat.smoothNumbers (4^k)

variable {p : ℕ} [hp : Fact p.Prime]

private lemma pair_index {j : ℕ} (hj : j < (p-5)/2) :
    pairValue p j % p = 2*j+4 := by
  exact residue (by omega) (by omega) (by omega)

theorem few_smooth_pairs {k D : ℕ} (hk : 2 ≤ k) (hd : 0 < D)
    (hl : 168 * (2:ℝ)^k + (k:ℝ) * Real.log D < Real.log p) :
    D * (smoothPairs p k).card < p := by
  apply smooth_sparse hk hp.out.pos hd hl (pairValue p)
  · intro i hi j hj he
    have ha := pair_index (p:=p) (mem_range.mp (mem_filter.mp hi).1)
    have hb := pair_index (p:=p) (mem_range.mp (mem_filter.mp hj).1)
    rw [he] at ha
    omega
  · intro j hj
    refine ⟨?_, (mem_filter.mp hj).2⟩
    rw [sq]
    exact Nat.mul_le_mul (Nat.mod_lt _ hp.out.pos).le (Nat.mod_lt _ hp.out.pos).le

def goodPairs (p k : ℕ) := range ((p-5)/2) \ smoothPairs p k

def scaled (p k b : ℕ) := (Icc 3 (p-3)).filter fun m =>
  ∃ q ∈ range p, q.Prime ∧ 4^k ≤ q ∧ R p m = q*b

private lemma choose_factor {k j : ℕ} (hj : j ∈ goodPairs p k) :
    ∃ b m : ℕ, b ∈ Icc 1 ((p-1)/4^k) ∧ (m = 2*j+4 ∨ m = p-(2*j+4)) ∧ m ∈ scaled p k b := by
  obtain ⟨hr,hn⟩ := mem_sdiff.mp hj
  have hl := mem_range.mp hr
  have hns : pairValue p j ∉ Nat.smoothNumbers (4^k) :=
    fun h => hn (mem_filter.mpr ⟨hr,h⟩)
  rw [Nat.mem_smoothNumbers'] at hns
  push Not at hns
  obtain ⟨q,hq,hd,hg⟩ := hns
  obtain ⟨m,hm,hd'⟩ : ∃ m, (m = 2*j+4 ∨ m = p-(2*j+4)) ∧ q ∣ R p m := by
    rcases hq.dvd_mul.mp hd with h|h
    · exact ⟨_,Or.inl rfl,h⟩
    · exact ⟨_,Or.inr rfl,h⟩
  have hm' : 3 ≤ m ∧ m ≤ p-3 := by omega
  have hpos := Nat.pos_of_ne_zero (rem_pos hp.out (i:=m) (by omega))
  have hlt : R p m < p := Nat.mod_lt _ hp.out.pos
  have hq' := lt_of_le_of_lt (Nat.le_of_dvd hpos hd') hlt
  obtain ⟨b,he⟩ := hd'
  have hb : 1 ≤ b := by
    by_contra! h
    rw [show b = 0 by omega,mul_zero] at he
    omega
  have hb' : b*4^k ≤ p-1 := calc
    _ ≤ b*q := Nat.mul_le_mul_left b hg
    _ = R p m := by rw [he,mul_comm]
    _ ≤ p-1 := by omega
  exact ⟨b,m,mem_Icc.mpr ⟨hb,(Nat.le_div_iff_mul_le (by positivity)).mpr hb'⟩,
    hm, mem_filter.mpr ⟨mem_Icc.mpr hm',q,mem_range.mpr hq',hq,hg,he⟩⟩

theorem many_good_pairs {k : ℕ} (hk : 2 ≤ k) (hp' : 1000 < p)
    (hl : 171 * (2:ℝ)^k < Real.log p) : 2*p < 5 * (goodPairs p k).card := by
  have hl' : 168 * (2:ℝ)^k + (k:ℝ) * Real.log 16 < Real.log p := by
    have h1 : (k:ℝ) < 2^k := by exact_mod_cast (Nat.lt_two_pow_self (n:=k))
    have h2 : Real.log 16 < 3 := by
      rw [show (16:ℝ)=2^4 by norm_num, Real.log_pow]
      norm_num
      linarith [Real.log_two_lt_d9]
    linarith [mul_le_mul_of_nonneg_left h2.le (Nat.cast_nonneg (α:=ℝ) k)]
  have hs := few_smooth_pairs (p:=p) hk (by decide : 0 < 16) (by simpa using hl')
  have hsub : smoothPairs p k ⊆ range ((p-5)/2) := filter_subset _ _
  rw [goodPairs,card_sdiff_of_subset hsub,card_range]
  omega

/-- A single b supplies many exact identities m! mod p = b*q with b < m. -/
theorem common_multiplier {k : ℕ} (hk : 2 ≤ k) (hp' : 1000 < p)
    (hl : 171 * (2:ℝ)^k < Real.log p) :
    ∃ b : ℕ, 1 ≤ b ∧ b*4^k < p ∧
      4^k < 3 * ((scaled p k b).filter fun m => p < 16*m).card := by
  have ho := Nat.odd_iff.mp (hp.out.odd_of_ne_two (by omega))
  have hs := many_good_pairs hk hp' hl
  let G := goodPairs p k
  let T := Icc 1 ((p-1)/4^k)
  choose! b m hb hm ht using (fun j (hj : j ∈ G) => choose_factor hj)
  have hmj : Set.InjOn m ↑G := by
    intro i hi j hj hij
    have a := hm i hi
    have d := hm j hj
    have ai := mem_range.mp (mem_sdiff.mp hi).1
    have aj := mem_range.mp (mem_sdiff.mp hj).1
    omega
  let I := G.filter fun j => p < 16 * m j
  have hI : p < 3*I.card := by
    have hbad : (G.filter fun j => ¬ p < 16 * m j).card ≤ (range (p/16+1)).card := by
      apply card_le_card_of_injOn m
      · intro j hj
        have := (mem_filter.mp hj).2
        exact mem_range.mpr (by omega)
      · intro i hi j hj hij
        exact hmj (mem_filter.mp hi).1 (mem_filter.mp hj).1 hij
    rw [card_range] at hbad
    have hsum := card_filter_add_card_filter_not (s:=G) (fun j => p < 16 * m j)
    change 2*p < 5*G.card at hs
    unfold I
    omega
  have he : T.card * (4^k/3) < I.card := by
    have hh : T.card * (4^k/3) * 3 ≤ p-1 := by
      rw [Nat.mul_assoc]
      apply le_trans (Nat.mul_le_mul_left _ (Nat.div_mul_le_self (4^k) 3))
      simp only [T,Nat.card_Icc,Nat.add_sub_cancel]
      exact Nat.div_mul_le_self _ _
    omega
  obtain ⟨c,hc,hf⟩ := exists_lt_card_fiber_of_mul_lt_card_of_maps_to
    (fun j hj => hb j (mem_filter.mp hj).1) he
  obtain ⟨hc1,hc2⟩ := mem_Icc.mp hc
  refine ⟨c,hc1,by have := (Nat.le_div_iff_mul_le (by positivity)).mp hc2; omega,?_⟩
  have hle : (I.filter (fun j => b j = c)).card ≤
      ((scaled p k c).filter fun n => p < 16*n).card := by
    apply card_le_card_of_injOn m
    · intro j hj
      obtain ⟨ha,h⟩ := mem_filter.mp hj
      obtain ⟨hg,hm'⟩ := mem_filter.mp ha
      rw [← h]
      exact mem_filter.mpr ⟨ht j hg,hm'⟩
    · intro i hi j hj hij
      exact hmj (mem_filter.mp (mem_filter.mp hi).1).1 (mem_filter.mp (mem_filter.mp hj).1).1 hij
  have := hf.trans_le hle
  omega

theorem one_deletion {k : ℕ} (hk : 2 ≤ k) (hp' : 1000 < p)
    (hl : 171 * (2:ℝ)^k < Real.log p) :
    ∃ b : ℕ, ∃ M : Finset ℕ, 1 ≤ b ∧ b*4^k < p ∧ 4^k < 3*M.card ∧
      ∀ m ∈ M, 2 < m ∧ m < p ∧ p < 16*m ∧ b < m ∧
        ∃ q : ℕ, q.Prime ∧ 4^k ≤ q ∧ q < p ∧ R p m = b*q ∧
          (m.factorial / b) % p = q := by
  obtain ⟨b,hb,hlb,h⟩ := common_multiplier hk hp' hl
  refine ⟨b,_,hb,hlb,h,?_⟩
  intro m hm
  obtain ⟨hg,hm'⟩ := mem_filter.mp hm
  obtain ⟨hi,q,hq,hp',hq',he⟩ := mem_filter.mp hg
  have hi' := mem_Icc.mp hi
  have hq0 := mem_range.mp hq
  have hbk := Nat.mul_le_mul_left b (Nat.pow_le_pow_right (by decide : 0 < 4) hk)
  have hbm : b < m := by omega
  rw [mul_comm] at he
  refine ⟨by omega,by omega,hm',hbm,q,hp',hq',hq0,he,?_⟩
  have hc := hp.out.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hb (by omega : b < p))
  have ha : b*(m.factorial / b) ≡ b*q [MOD p] := by
    rw [Nat.mul_div_cancel' (Nat.dvd_factorial hb hbm.le),← he]
    exact (Nat.mod_modEq _ _).symm
  exact Eq.trans (Nat.ModEq.cancel_left_of_coprime hc ha) (Nat.mod_eq_of_lt hq0)

/-- Uniform one-deletion theorem. The same integer b is removed for
    every index m in M. The resulting primes need not be distinct. -/
theorem uniform_deletion (hl : 5 < p) :
    let Y := (Real.log p / 512)^2
    ∃ b : ℕ, ∃ M : Finset ℕ, 1 ≤ b ∧ Y < 3*(M.card:ℝ) ∧
      ∀ m ∈ M, 2 < m ∧ m < p ∧ p < 16*m ∧ b < m ∧
        ∃ q : ℕ, q.Prime ∧ Y ≤ q ∧ q < p ∧ R p m = b*q ∧
          (m.factorial / b) % p = q := by
  have hp0 : (0:ℝ) < p := by exact_mod_cast hp.out.pos
  have hlog := Real.log_nonneg (by exact_mod_cast hp.out.pos : (1:ℝ) ≤ p)
  dsimp only
  by_cases h : Real.log p < 688
  · have hs : (Real.log p / 512)^2 < 2 := by
      have ht := pow_lt_pow_left₀ (show Real.log p / 512 < 688/512 by linarith)
        (by positivity) (by decide : 2 ≠ 0)
      linarith
    let b := (p-1)/2
    have ho := Nat.odd_iff.mp (hp.out.odd_of_ne_two (by omega))
    have hb : 1 ≤ b := by unfold b; omega
    have he : b*2 = p-1 := by unfold b; omega
    have hw : R p (p-1) = b*2 := by
      rw [he]
      have hw' : (p-1).factorial ≡ p-1 [MOD p] := by
        rw [← ZMod.natCast_eq_natCast_iff,ZMod.wilsons_lemma,
          Nat.cast_sub (by omega : 1 ≤ p),ZMod.natCast_self,Nat.cast_one,zero_sub]
      exact Eq.trans hw' (Nat.mod_eq_of_lt (by omega))
    refine ⟨b,{p-1},hb,by simp; linarith,?_⟩
    intro m hm
    obtain rfl := mem_singleton.mp hm
    refine ⟨by omega,by omega,by omega,by omega,2,Nat.prime_two,
      by exact_mod_cast hs.le,by omega,hw,?_⟩
    have hc := hp.out.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hb (by omega : b < p))
    have ha : b*((p-1).factorial / b) ≡ b*2 [MOD p] := by
      rw [Nat.mul_div_cancel' (Nat.dvd_factorial hb (by omega : b ≤ p-1)),← hw]
      exact (Nat.mod_modEq _ _).symm
    exact Eq.trans (Nat.ModEq.cancel_left_of_coprime hc ha) (Nat.mod_eq_of_lt (by omega))
  have h1000 : 1000 < p := by
    by_contra! h'
    have hq := Real.log_le_log hp0
      (by exact_mod_cast (show p ≤ 2^10 by omega) : (p:ℝ) ≤ 2^10)
    rw [Real.log_pow] at hq
    push_cast at hq
    linarith [Real.log_two_lt_d9]
  obtain ⟨k,hk,hu⟩ := exists_nat_pow_near
    (show 1 ≤ Real.log p/172 by linarith) (by norm_num : (1:ℝ)<2)
  have hk2 : 2 ≤ k := by
    by_contra! h'
    have hv := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (show k+1 ≤ 2 by omega)
    linarith
  have hp' : 171 * (2:ℝ)^k < Real.log p := by linarith [show 0 < (2:ℝ)^k by positivity]
  have hY : (Real.log p / 512)^2 ≤ (↑(4^k:ℕ):ℝ) := by
    rw [pow_succ] at hu
    push_cast
    rw [show (4:ℝ)^k = (2^k)^2 by rw [← pow_mul,mul_comm,pow_mul]; norm_num]
    exact pow_le_pow_left₀ (by positivity) (by linarith) _
  obtain ⟨b,M,hb,_,hm,hw⟩ := one_deletion hk2 h1000 hp'
  refine ⟨b,M,hb,lt_of_le_of_lt hY (by exact_mod_cast hm),?_⟩
  intro m hi
  obtain ⟨ha,hb',hc,hd,q,hq,hq',he,hf,hg⟩ := hw m hi
  exact ⟨ha,hb',hc,hd,q,hq,hY.trans (by exact_mod_cast hq'),he,hf,hg⟩

end OneDeletion

theorem OMA.solution : OMA.R_mo_243771_R2_H2_R1_H2_R1.H1 := by
  intro p hp hl
  let _ : Fact p.Prime := ⟨hp⟩
  exact OneDeletion.uniform_deletion hl
