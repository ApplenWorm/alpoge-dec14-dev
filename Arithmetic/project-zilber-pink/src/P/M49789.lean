module

public import P.M23163

public import P.M52599

namespace w357961.w534253.w357961.w080701.Indep
export _root_.w357961.w080701.Indep (mono symm)
end w357961.w534253.w357961.w080701.Indep
namespace w357961.w534253.w357961.w080701
export _root_.w357961.w080701 (w525773 w510632 w728385 w665105 w659106 w834876)
end w357961.w534253.w357961.w080701
namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

open Filter Topology MeasureTheory

open scoped NNReal BigOperators

noncomputable section

namespace w357961.w534253.w357961.w080701
open _root_.w357961 _root_.w357961.w080701

open w903466 v767560

section w067722

variable {τ Γ Δ Θ : Type} [Fintype τ] [DecidableEq τ] [Fintype Γ] {e : τ → w131897 → Γ}

omit [Fintype τ] [DecidableEq τ] in
theorem w369767.surjective {Z : w131897 → Γ} (h : w369767 Z) : Function.Surjective Z := fun c => by
  by_contra hc
  have h0 := h.2 c
  simp [v780494, not_exists.1 hc] at h0
  exact Nat.cast_ne_zero.2 (Fintype.card_pos_iff.2 ⟨c⟩).ne' h0.symm

omit [Fintype τ] [DecidableEq τ] in
theorem w369767.w461396 {Z Z' : w131897 → Γ} (h : w369767 Z) (e : ∀ ω ω', Z ω = Z ω' ↔ Z' ω = Z' ω') :
    w369767 Z' := by
  have hs := h.surjective
  let f : Γ → Γ := fun c => Z' (hs c).choose
  have hf : ∀ ω, f (Z ω) = Z' ω := fun ω => (e _ _).1 (hs (Z ω)).choose_spec
  have hinj : Function.Injective f := fun a b hab => by
    simpa only [(hs a).choose_spec, (hs b).choose_spec] using (e _ _).2 hab
  simpa [hf] using w063112.w523873 h (Equiv.ofBijective f hinj.bijective_of_finite)

theorem w263571 (he : w369767 fun ω a => e a ω) (P : τ → Prop) [DecidablePred P] :
    w369767 (v908891 (fun ω (a : {a // P a}) => e a ω) fun ω (a : {a // ¬P a}) => e a ω) :=
  w063112.w523873 he (Equiv.piEquivPiSubtypeProd P fun _ => Γ)

theorem w133732 (he : w369767 fun ω a => e a ω) (P : τ → Prop) {Z : w131897 → Δ} {Z' : w131897 → Θ}
    (w512847 : ∀ ω ω', (∀ a, P a → e a ω = e a ω') → Z ω = Z ω')
    (hZ' : ∀ ω ω', (∀ a, ¬P a → e a ω = e a ω') → Z' ω = Z' ω') : Indep Z Z' := by
  classical
  exact Indep.mono (w250976.1 (w263571 he P)).2.2
    (fun ω ω' hw => w512847 ω ω' fun a ha => congrFun hw ⟨a, ha⟩)
    fun ω ω' hw => hZ' ω ω' fun a ha => congrFun hw ⟨a, ha⟩

omit [Fintype τ] [DecidableEq τ] in
theorem w644385 {E₁ E₂ : w131897 → Γ} : (w369767 fun ω α => ![E₁, E₂] α ω) ↔ w369767 (v908891 E₁ E₂) := by
  refine ⟨fun h => w063112.w523873 h (finTwoArrowEquiv Γ), fun h => ?_⟩
  convert w063112.w523873 h (finTwoArrowEquiv Γ).symm using 2 with ω
  simp [funext_iff, Fin.forall_fin_two]

variable {K : Type} [Field K] {W : w058570 K} [W.IsDense]

theorem w845605 (he : w369767 fun ω a => e a ω) (s : Finset τ) {Z : w131897 → Δ}
    (w512847 : ∀ ω ω', Z ω = Z ω' ↔ ∀ a ∈ s, e a ω = e a ω') :
    w851296 W Z = w381257 s fun a => w851296 W (e a) := by
  classical
  obtain ⟨𝒦, hK, hx, -⟩ := w525773 (w834876.1 he).2 (x := fun a => w851296 W (e a))
    fun a => ⟨w386961 ((w834876.1 he).1 a).1, w866599 ((w834876.1 he).1 a).1⟩
  induction s using Finset.induction_on generalizing Δ with
  | empty =>
    rw [w728385 (by simp), w715882 (Z' := fun _ : w131897 => ())
      (fun ω ω' _ => (w512847 ω ω').2 (by simp)) (fun _ _ _ => rfl), w246748]
  | insert a s ha ih =>
    rw [w665105 hK ha fun i _ => hx i, ← ih (Z := fun ω (b : s) => e b ω)
      (fun ω ω' => by simp [funext_iff]), ← (w878789 (w133732 he (· = a) (Z := e a)
      (Z' := fun ω (b : s) => e b ω) (fun ω ω' h => h a rfl)
      fun ω ω' h => funext fun b => h b (by rintro rfl; exact ha b.2))).1]
    exact w715882 (fun ω ω' h => by simp_all [funext_iff]) fun ω ω' h => by simp_all

omit [Fintype τ] [DecidableEq τ] [Fintype Γ] in
theorem w075432 {Z : w131897 → Δ} {Z' : w131897 → Θ} (h : Indep Z Z') {y : W.M.F} (hy : v050344 Z y) :
    w530770 y (w851296 W (v908891 Z Z')) = w530770 y (w851296 W Z) ∧ w530770 y (w851296 W Z') = 0 := by
  refine ⟨?_, by rw [w044525]; exact w145035 (Indep.symm h) (w386961 h.2.1) (w866599 h.2.1) hy⟩
  obtain ⟨-, hip, -⟩ := w986775 (Indep.symm h) (x := w851296 W Z') (x' := 0) (y := w851296 W Z) (y' := y)
    (w386961 h.2.1) (fun _ _ => by rw [w044525, w087532])
    (by simpa using w386961 h.2.1) (w866599 h.2.1) (fun g _ => w834850 g) (w866599 h.1) hy
  rw [w661912 0 y, w360789, w087532, zero_add] at hip
  rw [(w878789 h).1, w661912, w044525, hip, w044525]

end w067722

section Frames

variable {p : ℕ} [Fact p.Prime] {σ : Type} [Fintype σ] {n : ℕ}

private theorem w423946 (p a b : ℕ) :
    ∀ i : ℕ, a % p ^ i = b % p ^ i ↔ ∀ k < i, a / p ^ k % p = b / p ^ k % p
  | 0 => by simp [Nat.mod_one]
  | i + 1 => by
    have hd := pow_dvd_pow p i.le_succ
    rw [Nat.forall_lt_succ_right, ← w423946 p a b i]
    refine ⟨fun h => ⟨?_, ?_⟩, fun ⟨h1, h2⟩ => by rw [Nat.mod_pow_succ, Nat.mod_pow_succ, h1, h2]⟩
    · rw [← Nat.mod_mod_of_dvd a hd, h, Nat.mod_mod_of_dvd b hd]
    · rw [← Nat.mod_mul_right_div_self, ← Nat.mod_mul_right_div_self b, ← pow_succ, h]

theorem w459080 {i : ℕ} (hi : i ≤ n) (x y : ZMod (p ^ n)) :
    v040221 p i x = v040221 p i y ↔ ∀ k < i, w117678 p k x = w117678 p k y := by
  simp only [v040221, w117678, ZMod.natCast_eq_natCast_iff']
  exact w423946 p x.val y.val i

def w111980 (a : σ → ZMod (p ^ n)) (E : σ → w131897 → ZMod (p ^ n)) : w131897 → ZMod (p ^ n) := fun ω =>
  (Equiv.ofBijective _ (w510632 n)).symm fun i : Fin n => w020511 i a E ω

theorem w302150 (a : σ → ZMod (p ^ n)) (E : σ → w131897 → ZMod (p ^ n)) {i : ℕ} (hi : i < n) :
    w117678 p i ∘ w111980 a E = w020511 i a E :=
  funext fun ω => congrFun ((Equiv.ofBijective _ (w510632 (p := p) n)).apply_symm_apply
    (fun j : Fin n => w020511 j a E ω)) ⟨i, hi⟩

def w933111 (E L : σ → w131897 → ZMod (p ^ n)) : Prop := ∀ i ≤ n, ∀ ω ω',
  (∀ α, v040221 p i (E α ω) = v040221 p i (E α ω')) ↔ ∀ α, v040221 p i (L α ω) = v040221 p i (L α ω')

variable [DecidableEq σ] {E L : σ → w131897 → ZMod (p ^ n)}

omit [Fintype σ] [DecidableEq σ] in
theorem w933111.v569334 (h : w933111 E L) (ω ω' : w131897) :
    (fun α => E α ω) = (fun α => E α ω') ↔ (fun α => L α ω) = fun α => L α ω' := by
  simpa only [w517652, funext_iff] using h n le_rfl ω ω'

theorem w933111.w405995 (h : w933111 E L) (hE : w369767 fun ω α => E α ω) : w369767 fun ω α => L α ω :=
  hE.w461396 h.v569334

theorem w210828 (E : σ → w131897 → ZMod (p ^ n)) {g : Matrix σ σ (ZMod (p ^ n))} (hg : IsUnit g) :
    w933111 E fun α => v957874 (g α) E := by
  intro i hi ω ω'
  set M := (ZMod.castHom (pow_dvd_pow p hi) (ZMod (p ^ i))).mapMatrix g
  have key : ∀ ω, (fun α => v040221 p i (v957874 (g α) E ω)) = M.mulVec fun β => v040221 p i (E β ω) := by
    intro ω; funext α
    simp only [v957874, w659106 hi, map_sum, map_mul, M, Matrix.mulVec, dotProduct, RingHom.mapMatrix_apply,
      Matrix.map_apply]
  beta_reduce
  rw [← funext_iff, ← funext_iff, key, key, (Matrix.mulVec_injective_of_isUnit (hg.map _)).eq_iff]

theorem w790421 (x : ZMod (p ^ (n + 1))) :
    w117678 p 0 x = ZMod.castHom (dvd_pow_self p n.succ_ne_zero) (ZMod p) x := by
  rw [ZMod.castHom_apply, ZMod.cast_eq_val, w117678, pow_zero, Nat.div_one]

theorem w259813 (E : σ → w131897 → ZMod (p ^ (n + 1))) {g : Matrix σ σ (ZMod (p ^ (n + 1)))}
    (hg : IsUnit g) :
    w933111 E fun α => w111980 (g α) E := by
  intro i hi ω ω'
  set M := (ZMod.castHom (dvd_pow_self p n.succ_ne_zero) (ZMod p)).mapMatrix g
  have key : ∀ k < n + 1, ∀ ω,
      (fun α => w117678 p k (w111980 (g α) E ω)) = M.mulVec fun β => w117678 p k (E β ω) := by
    intro k hk ω; funext α
    rw [← Function.comp_apply (f := w117678 p k), w302150 _ _ hk]
    simp only [w020511, v957874, Matrix.mulVec, dotProduct, M, RingHom.mapMatrix_apply, Matrix.map_apply,
      Function.comp, w790421]
  have hk : ∀ k < i, ((∀ α, w117678 p k (w111980 (g α) E ω) = w117678 p k (w111980 (g α) E ω')) ↔
      ∀ β, w117678 p k (E β ω) = w117678 p k (E β ω')) := fun k hki => by
    rw [← funext_iff, ← funext_iff, key k (hki.trans_le hi), key k (hki.trans_le hi)]
    exact (Matrix.mulVec_injective_of_isUnit (hg.map _)).eq_iff
  beta_reduce
  simp only [w459080 hi]
  exact ⟨fun hE α k hki => (hk k hki).2 (fun β => hE β k hki) α,
    fun hL α k hki => (hk k hki).1 (fun β => hL β k hki) α⟩

theorem w775807 (hE : w369767 fun ω α => E α ω) :
    w369767 fun ω (a : σ × Fin n) => (w117678 p a.2 ∘ E a.1) ω :=
  w063112.w523873 hE ((Equiv.piCongrRight fun _ =>
    Equiv.ofBijective _ (w510632 (p := p) n)).trans (Equiv.curry _ _ _).symm)

end Frames

end w357961.w534253.w357961.w080701
