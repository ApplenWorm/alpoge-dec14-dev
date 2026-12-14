import P.M25012
import Q.M54411

section

noncomputable section
namespace w439130.w966260.v052606
open w548559

variable {p : ℕ} [Fact p.Prime] {S : Type} [CommRing S] {Φ : w560912 S} {α m : ℕ} {γ δ : ℤ}
  {a b : WittVector p S}

omit [Fact p.Prime] in
theorem w403795.w472995 (hΦ : Monotone Φ.F) (ha : w403795 p Φ α γ m a) {j : ℕ} (hj : j ≤ m) :
    w265716 Φ (γ + α * j) j a := fun i hi =>
  hΦ (mul_le_mul_of_nonneg_right (by gcongr) (by positivity)) (ha i (hi.trans hj))

omit [Fact p.Prime] in
theorem w403795.mono (hΦ : Monotone Φ.F) (ha : w403795 p Φ α γ m a) (h : γ ≤ δ) :
    w403795 p Φ α δ m a :=
  fun j hj => hΦ (mul_le_mul_of_nonneg_right (by linarith) (by positivity)) (ha j hj)

theorem w403795.v665726 : w403795 p Φ α γ m (0 : WittVector p S) := fun j _ => by
  rw [WittVector.zero_coeff]
  exact zero_mem _

theorem w403795.add (hΦ : Monotone Φ.F) (ha : w403795 p Φ α γ m a) (hb : w403795 p Φ α γ m b) :
    w403795 p Φ α γ m (a + b) :=
  fun j hj => (w265716.add (ha.w472995 hΦ hj) (hb.w472995 hΦ hj)) j le_rfl

theorem w403795.v480196 (hΦ : Monotone Φ.F) (ha : w403795 p Φ α γ m a) : w403795 p Φ α γ m (-a) :=
  fun j hj => (w265716.v480196 (ha.w472995 hΦ hj)) j le_rfl

theorem w403795.v078602 (hΦ : Monotone Φ.F) {ι : Type} {t : Finset ι} {c : ι → WittVector p S}
    (h : ∀ i ∈ t, w403795 p Φ α γ m (c i)) : w403795 p Φ α γ m (∑ i ∈ t, c i) := by
  classical
  induction t using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact w403795.v665726
  | insert i t hi ih =>
    rw [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).add hΦ
        (ih fun l hl => h l (Finset.mem_insert_of_mem hl))

omit [Fact p.Prime] in
theorem w403795.w282900 (hΦ : Monotone Φ.F) (ha : w265716 Φ γ m a) : w403795 p Φ α γ m a :=
  fun j hj => hΦ (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity))
      (by positivity))
    (ha j hj)

omit [Fact p.Prime] in
theorem w403795.w968619 (hΦ : Monotone Φ.F) (ha : w265716 Φ γ m a) (h0 : a.coeff 0 = 0) :
    w403795 p Φ α (γ - α) m a := by
  intro j hj
  rcases Nat.eq_zero_or_pos j with rfl | hj0
  · rw [h0]
    exact zero_mem _
  · refine hΦ (mul_le_mul_of_nonneg_right ?_ (by positivity)) (ha j hj)
    have h1 : (1 : ℤ) ≤ j := by exact_mod_cast hj0
    have hα : (0 : ℤ) ≤ α := by positivity
    nlinarith [mul_le_mul_of_nonneg_left h1 hα]

theorem w403795.w326395 {i : ℕ} {x : S} (hx : x ∈ Φ.F ((γ + α * i) * (p : ℤ) ^ i)) :
    w403795 p Φ α γ m (w582300.w326395 p i x) := by
  intro j _
  rw [w582300.w109176]
  split_ifs with h
  · subst h
    exact hx
  · exact zero_mem _

theorem w403795.congr (ha : w403795 p Φ α γ m a)
    (h : WittVector.truncate (m + 1) a = WittVector.truncate (m + 1) b) : w403795 p Φ α γ m b := by
  intro j hj
  have := congrArg (fun x => x.coeff ⟨j, Nat.lt_succ_of_le hj⟩) h
  simp only [WittVector.coeff_truncate] at this
  rw [← this]
  exact ha j hj

theorem w403795.mul [CharP S p] (hΦ : Monotone Φ.F) (ha : w403795 p Φ α γ m a)
    (hb : w403795 p Φ α δ m b) :
    w403795 p Φ α (γ + δ) m (a * b) := by
  refine w403795.congr (a := (∑ i ∈ Finset.range (m + 1), w582300.w326395 p i (a.coeff i)) *
    (∑ i ∈ Finset.range (m + 1), w582300.w326395 p i (b.coeff i))) ?_ ?_
  · rw [Finset.sum_mul_sum]
    refine w403795.v078602 hΦ fun i hi => w403795.v078602 hΦ fun l hl => ?_
    rw [w582300.w943349]
    apply w403795.w326395
    have hi' : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hl' : l ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
    have h1 := Φ.pow (ha i hi') (p ^ l)
    have h2 := Φ.pow (hb l hl') (p ^ i)
    convert Φ.mul h1 h2 using 2
    push_cast
    ring
  · rw [map_mul, map_mul, ← w582300.w354802, ← w582300.w354802]

def w236183 (hΦ : Monotone Φ.F) (α : ℕ) (γ : ℤ) (m : ℕ) : AddSubgroup (WittVector p S) where
  carrier := {a | w403795 p Φ α γ m a}
  add_mem' ha hb := w403795.add hΦ ha hb
  zero_mem' := w403795.v665726
  neg_mem' ha := w403795.v480196 hΦ ha

def w677837 [CharP S p] (hΦ : Monotone Φ.F) (α m : ℕ) : w560912 (WittVector p S) where
  F γ := w236183 hΦ α γ m
  one := by
    show w403795 p Φ α 0 m 1
    exact w403795.w282900 hΦ w265716.v122109
  mul {x y u v} hu w573381 := by
    show w403795 p Φ α (x + y) m (u * v)
    exact w403795.mul hΦ hu w573381

theorem w659601 (j : ℕ) (a b : WittVector p S) :
    (a + b).coeff j - a.coeff j - b.coeff j
      = (WittVector.select (· < j) a + WittVector.select (· < j) b).coeff j := by
  classical
  let P : ℕ → Prop := fun l => l < j
  have w996693 : ∀ (Q : ℕ → Prop) [DecidablePred Q] (x : WittVector p S) (l : ℕ),
      (WittVector.select Q x).coeff l = if Q l then x.coeff l else 0 := by
    intro Q _ x l
    simp [WittVector.select]
  set c := WittVector.select P a + WittVector.select P b with hc
  set a2 := WittVector.select (fun i => ¬P i) a
  set w583709 := WittVector.select (fun i => ¬P i) b
  set c2 := WittVector.select (fun i => ¬P i) c
  have hi : ∀ (x : WittVector p S), ∀ l < j, (WittVector.select (fun i => ¬P i) x).coeff l = 0 := by
    intro x l hl
    rw [w996693]
    simp [P, hl]
  have e : a + b = WittVector.select P c + (c2 + (a2 + w583709)) := by
    have w986238 : WittVector.select P a + a2 = a := WittVector.select_add_select_not P a
    have w779527 : WittVector.select P b + w583709 = b := WittVector.select_add_select_not P b
    rw [← add_assoc, WittVector.select_add_select_not, hc]
    linear_combination -w986238 - w779527
  have hab := v463352.w394201 (hi a) (hi b)
  have hcab := v463352.w394201 (x := c2) (hi c) hab.1
  rw [e, WittVector.coeff_add_of_disjoint j, hcab.2, hab.2]
  · rw [w996693]
    simp only [P, lt_irrefl, ↓reduceIte]
    have h1 : c2.coeff j = c.coeff j := by rw [w996693]; simp [P]
    have h2 : a2.coeff j = a.coeff j := by rw [w996693]; simp [P]
    have h3 : w583709.coeff j = b.coeff j := by rw [w996693]; simp [P]
    rw [h1, h2, h3]
    ring
  · intro l
    by_cases hl : l < j
    · exact Or.inr (hcab.1 l hl)
    · left
      rw [w996693]
      simp [P, hl]

omit [Fact p.Prime] in
theorem w403795.w410563 (hΦ : Monotone Φ.F) (ha : w403795 p Φ α γ m a) {j : ℕ} (hj : j ≤ m) :
    w265716 Φ (γ - α + α * j) j (WittVector.select (· < j) a) := by
  intro l hl
  have w996693 : (WittVector.select (· < j) a).coeff l = if l < j then a.coeff l else 0 := by
    simp [WittVector.select]
  rw [w996693]
  split_ifs with h
  · refine hΦ (mul_le_mul_of_nonneg_right ?_ (by positivity)) (ha l (hl.trans hj))
    have h1 : (l : ℤ) + 1 ≤ j := by exact_mod_cast h
    have hα : (0 : ℤ) ≤ α := by positivity
    nlinarith [mul_le_mul_of_nonneg_left h1 hα]
  · exact zero_mem _

theorem w403795.w329539 (hΦ : Monotone Φ.F) (ha : w403795 p Φ α γ m a)
    (hb : w403795 p Φ α γ m b) {j : ℕ}
    (hj : j ≤ m) : (a + b).coeff j - a.coeff j - b.coeff j ∈ Φ.F
        ((γ - α + α * j) * (p : ℤ) ^ j) := by
  rw [w659601]
  exact (w265716.add (ha.w410563 hΦ hj) (hb.w410563 hΦ hj)) j le_rfl

theorem w403795.w576146 (hΦ : Monotone Φ.F) {ι : Type} (t : Finset ι) (c : ι → WittVector p S)
    (h : ∀ i ∈ t, w403795 p Φ α γ m (c i)) {j : ℕ} (hj : j ≤ m) :
    (∑ i ∈ t, c i).coeff j - ∑ i ∈ t, (c i).coeff j ∈ Φ.F ((γ - α + α * j) * (p : ℤ) ^ j) := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, Finset.sum_empty, WittVector.zero_coeff, sub_self]
    exact zero_mem _
  | insert i t hi ih =>
    have hmem : ∀ l ∈ t, w403795 p Φ α γ m (c l) := fun l hl => h l (Finset.mem_insert_of_mem hl)
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    have e : (c i + ∑ l ∈ t, c l).coeff j - ((c i).coeff j + ∑ l ∈ t, (c l).coeff j)
        = ((c i + ∑ l ∈ t, c l).coeff j - (c i).coeff j - (∑ l ∈ t, c l).coeff j)
          + ((∑ l ∈ t, c l).coeff j - ∑ l ∈ t, (c l).coeff j) := by ring
    rw [e]
    exact add_mem (w403795.w329539 hΦ (h i (Finset.mem_insert_self _ _)) (w403795.v078602 hΦ hmem) hj)
      (ih hmem)

end w439130.w966260.v052606

theorem w439130.w966260.v052606.w741635 : ∀ (p : ℕ) [Fact p.Prime], w439130.w966260.v052606.w048226 p := by
  intro p _ S _ _ Φ α m hΦ
  refine ⟨⟨w677837 hΦ α m, fun γ δ h a ha => w403795.mono hΦ ha h, fun γ a => Iff.rfl⟩,
    fun γ a ha => ⟨w403795.w282900 hΦ ha, fun h0 => w403795.w968619 hΦ ha h0⟩,
    fun γ ι t c hc j _ hjm => w403795.w576146 hΦ t c hc hjm⟩

end

end

section

noncomputable section

namespace w439130.w966260.v052606

namespace w031176

open MvPolynomial w548559

section w397142

def w719803 {S : Type} [Zero S] (step : (ℕ → S) → ℕ → S) (j : ℕ) : S :=
  step (fun k => if _h : k < j then w719803 step k else 0) j
termination_by j

theorem w615627 {S : Type} [Zero S] (step : (ℕ → S) → ℕ → S)
    (w424931 : ∀ e e' j, (∀ k < j, e k = e' k) → step e j = step e' j) (j : ℕ) :
    w719803 step j = step (w719803 step) j := by
  rw [w719803]
  exact w424931 _ _ _ fun k hk => by simp [hk]

end w397142

section Degree

variable {K : Type} [Field K] {R : Type} [CommRing R] [Algebra K R] {s H : ℕ}

theorem w585398 {σ Λ : Type} [CommRing Λ] (i : σ) (Q : MvPolynomial σ Λ) :
    (pderiv i Q).totalDegree ≤ Q.totalDegree := by
  classical
  conv_lhs => rw [Q.as_sum]
  rw [map_sum]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun b hb => ?_)
  rw [pderiv_monomial]
  refine (totalDegree_monomial_le _ _).trans (le_trans ?_ (le_totalDegree hb))
  have e := tsub_add_cancel_of_le (tsub_le_self : b - Finsupp.single i 1 ≤ b)
  conv_rhs => rw [← e]
  rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)]
  exact Nat.le_add_left _ _

end Degree

section Basic

theorem w599059 {p : ℕ} {S : Type} [CommRing S] (j n : ℕ) (a : WittVector p S) :
    (v463352.v159054 j a).coeff n = if n ≤ j then a.coeff n else 0 := rfl

end Basic

section Witt

variable (p : ℕ) {K : Type} [Field K] {R : Type} [CommRing R] [Algebra K R]

variable {s : ℕ}

variable [Fact p.Prime] {H g : ℕ} {Φ : w943908 K R s H} {y : R} {ξ : Fin s → R}

end Witt

end w031176

end w439130.w966260.v052606

end

end

section

noncomputable section
namespace w439130.w966260.v052606.w817985
open MvPolynomial w548559 w357961.w560388.w846893 w439130.w966260.v052606

section Weight
variable {p : ℕ}

theorem v551194 {σ : Type} [Fintype σ] (w : σ → ℕ) (b : σ →₀ ℕ) :
    Finsupp.weight w b = ∑ v, b v * w v := by
  rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp)]
  simp only [smul_eq_mul]

theorem w198637 {σ : Type} [Fintype σ] {w w' : σ → ℕ} (h : ∀ v, w v ≤ w' v) (b : σ →₀ ℕ) :
    Finsupp.weight w b ≤ Finsupp.weight w' b := by
  rw [v551194, v551194]
  exact Finset.sum_le_sum fun v _ => Nat.mul_le_mul_left _ (h v)

theorem w268167 {s m : ℕ} (i : Fin s) (v : Fin s × Fin m) : w125640 p i v ≤ w944057 p v := by
  unfold w125640 w944057
  split_ifs
  · exact Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
  · exact Nat.zero_le _

variable [Fact p.Prime]

theorem w163867 {s m : ℕ} (b : Fin s × Fin m →₀ ℕ) (v : Fin s × Fin m) :
    b v ≤ Finsupp.weight (w944057 p) b := by
  have w573381 : 0 < w944057 p v := by
    unfold w944057
    exact Nat.mul_pos (Nat.succ_pos _) (pow_pos (Fact.out : p.Prime).pos _)
  rw [v551194]
  calc b v ≤ b v * w944057 p v := Nat.le_mul_of_pos_right _ w573381
    _ ≤ ∑ u, b u * w944057 p u :=
      Finset.single_le_sum (f := fun u => b u * w944057 p u) (fun _ _ => Nat.zero_le _)
          (Finset.mem_univ v)

theorem w453686 (s m N : ℕ) :
    {b : Fin s × Fin m →₀ ℕ | Finsupp.weight (w944057 p) b ≤ N}.Finite := by
  refine (Set.finite_range fun f : Fin s × Fin m → Fin (N + 1) =>
    Finsupp.equivFunOnFinite.symm fun v => (f v : ℕ)).subset fun b hb => ?_
  refine ⟨fun v => ⟨b v, Nat.lt_succ_of_le ((w163867 b v).trans hb)⟩, ?_⟩
  ext v
  simp

end Weight

section Shell
variable (p : ℕ) [Fact p.Prime] {s m : ℕ} (l : ℕ)

end Shell

section Degree
variable {K R : Type} [Field K] [CommRing R] [Algebra K R] {s H : ℕ} (Φ : w943908 K R s H)

end Degree

section Edge
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p] {R : Type} [CommRing R]
  [Algebra K R]
  {s H : ℕ} (Φ : w943908 K R s H)

end Edge

section Frames
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p] {R : Type} [CommRing R]
  [Algebra K R]
  {s H g m : ℕ} {Φ : w943908 K R s H} {B : Type} [DecidableEq B] (𝒯 : v370472 p K Φ g B)
  (η : B → Fin m → w632181 R s m) (N : ℕ)

end Frames

section w791034
variable {s m : ℕ}

variable (K : Type) [Field K]

end w791034

section Arithmetic

end Arithmetic

end w439130.w966260.v052606.w817985

end

end

section

namespace w439130.w966260.v052606

theorem w135401 {K U R ι : Type} [Field K] [AddCommGroup U] [Module K U]
    [Module.Finite K U] [AddCommGroup R] [Module K R] [DecidableEq ι] (st : ι → ℕ)
    (f : ι → U →ₗ[K] R) (W : ι → Submodule K R) (hW : ∀ n, Module.Finite K (W n))
    (hf : ∀ n u, (∀ n', st n' < st n → f n' u = 0) → f n u ∈ W n) (s : Finset ι) :
    (∀ n ∈ s, ∀ n', st n' < st n → n' ∈ s) →
      Module.finrank K U ≤
        Module.finrank K ↥(⨅ n ∈ s, LinearMap.ker (f n)) + ∑ n ∈ s, Module.finrank K (W n) := by
  induction s using Finset.induction_on_max_value st with
  | empty =>
    intro _
    have htop : (⨅ n ∈ (∅ : Finset ι), LinearMap.ker (f n)) = ⊤ :=
      le_antisymm le_top (le_iInf fun n => le_iInf fun h => by simp at h)
    rw [htop, finrank_top]
    exact Nat.le_add_right _ _
  | insert a s ha hmax ih =>
    intro w005232
    have w754823 : ∀ n ∈ s, ∀ n', st n' < st n → n' ∈ s := by
      intro n hn n' hlt
      rcases Finset.mem_insert.mp (w005232 n (Finset.mem_insert_of_mem hn) n' hlt) with h | h
      · subst h; exact absurd (hmax n hn) (not_le.mpr hlt)
      · exact h
    have key := ih w754823
    have w660186 : ∀ u ∈ ⨅ n ∈ s, LinearMap.ker (f n), f a u ∈ W a := by
      intro u hu
      refine hf a u fun n' hlt => ?_
      rcases Finset.mem_insert.mp (w005232 a (Finset.mem_insert_self a s) n' hlt) with h | h
      · subst h; exact absurd hlt (lt_irrefl _)
      · simp only [Submodule.mem_iInf, LinearMap.mem_ker] at hu
        exact hu n' h
    haveI := hW a
    let ψ := f a ∘ₗ (⨅ n ∈ s, LinearMap.ker (f n)).subtype
    have hrange : Module.finrank K (LinearMap.range ψ) ≤ Module.finrank K (W a) := by
      apply Submodule.finrank_mono
      rintro _ ⟨u, rfl⟩
      exact w660186 u u.2
    have w441061 : (LinearMap.ker ψ).map (⨅ n ∈ s, LinearMap.ker (f n)).subtype =
        ⨅ n ∈ insert a s, LinearMap.ker (f n) := by
      rw [LinearMap.ker_comp, Submodule.map_comap_subtype, Finset.iInf_insert]
      exact inf_comm _ _
    have hrn := LinearMap.finrank_range_add_finrank_ker ψ
    have hk : Module.finrank K (LinearMap.ker ψ) =
        Module.finrank K ↥(⨅ n ∈ insert a s, LinearMap.ker (f n)) := by
      rw [← w441061, Submodule.finrank_map_subtype_eq]
    rw [Finset.sum_insert ha]
    omega

theorem w193993 : ∀ (K : Type) [Field K], w959609 K := by
  intro K _ U R ι _ _ _ _ _ _ st f W hW hf hlt
  classical
  have h := w135401 st f W hW hf Finset.univ
    (fun _ _ _ _ => Finset.mem_univ _)
  have hpos : 0 < Module.finrank K ↥(⨅ n ∈ (Finset.univ : Finset ι), LinearMap.ker (f n)) := by
    omega
  obtain ⟨⟨u, hu⟩, w713276⟩ := Module.finrank_pos_iff_exists_ne_zero.mp hpos
  refine ⟨u, fun h0 => w713276 (Subtype.ext h0), fun n => ?_⟩
  simp only [Submodule.mem_iInf, LinearMap.mem_ker] at hu
  exact hu n (Finset.mem_univ n)

end w439130.w966260.v052606

end
