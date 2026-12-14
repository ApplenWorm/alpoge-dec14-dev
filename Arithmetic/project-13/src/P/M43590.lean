import P.M19389
import P.M41287

open scoped NNReal BigOperators
noncomputable section
namespace w439130.w906888.w565755.v249888
open w357961 w357961.w075803 w903466 w439130.w906888

namespace w413537

variable {p : ℕ} [Fact p.Prime]

theorem w008069 {ρ : Type} [Fintype ρ] [DecidableEq ρ] {M : Matrix ρ ρ (v608917 p)}
    (hM : IsUnit M.det) : w012146 M := by
  have w557112 : IsUnit ((WittVector.constantCoeff : v608917 p →+* w080701.w702044 p).mapMatrix M).det := by
    rw [← RingHom.map_det]; exact hM.map _
  have key := Matrix.linearIndependent_rows_of_isUnit ((Matrix.isUnit_iff_isUnit_det _).2 w557112)
  unfold w012146
  convert key using 1
  funext α l
  simp [Matrix.row, WittVector.constantCoeff_apply]

theorem w034562 {ρ : Type} [Fintype ρ] [DecidableEq ρ] {d : ρ → v608917 p}
    (hd : ∀ r, IsUnit (d r)) :
    w012146 (Matrix.diagonal d) :=
  w008069 (by rw [Matrix.det_diagonal]; exact IsUnit.prod_univ_iff.mpr hd)

theorem w117545 {v : v608917 p} (w573381 : (p : v608917 p) ∣ v - 1) : IsUnit v := by
  apply WittVector.isUnit_of_coeff_zero_ne_zero
  obtain ⟨y, hy⟩ := w573381
  have h0 : WittVector.constantCoeff (v - 1) = 0 := by
    rw [hy, map_mul, map_natCast, CharP.cast_eq_zero, zero_mul]
  rw [map_sub, map_one, sub_eq_zero, WittVector.constantCoeff_apply] at h0
  rw [h0]; exact one_ne_zero

theorem w543526 {n : ℕ} (f : Fin n → ℝ≥0) (m c : ℕ) : w499190 f (m + c) ≤ w499190 f m := by
  unfold w499190
  refine Finset.sum_le_sum fun j _ => ?_
  by_cases h : m + c ≤ (j : ℕ)
  · simp [h, show m ≤ (j : ℕ) by omega]
  · simp [h]

theorem w934001 {ρ : Type} [Fintype ρ] [DecidableEq ρ] {x y : ρ} (hxy : x ≠ y)
    (s : v608917 p) :
    Matrix.transvection x y s =
      (1 : Matrix ρ ρ (v608917 p)).updateRow x (Pi.single x 1 + s • (Pi.single y 1 : ρ → v608917 p)) := by
  refine Matrix.ext fun r l => ?_
  by_cases hr : r = x
  · subst hr
    by_cases hl : l = r
    · subst hl; simp [Matrix.transvection, hxy.symm]
    · by_cases w331628 : l = y
      · subst w331628; simp [Matrix.transvection, hxy]
      · simp [Matrix.transvection, hl, w331628, Ne.symm hl, Ne.symm w331628]
  · simp [Matrix.transvection, hr, Ne.symm hr]

def w581503 {ρ : Type} [DecidableEq ρ] (x y : ρ) (v : (v608917 p)ˣ) : ρ → v608917 p :=
  fun r => if r = x then (v : v608917 p) else if r = y then ((v⁻¹ : (v608917 p)ˣ) : v608917 p) else 1

theorem w952833 {ρ : Type} [Fintype ρ] [DecidableEq ρ] {x y : ρ} (hxy : x ≠ y)
    (v : (v608917 p)ˣ) :
    Matrix.diagonal (w581503 x y v) = Matrix.transvection x y (v : v608917 p) *
      (Matrix.transvection y x (-((v⁻¹ : (v608917 p)ˣ) : v608917 p)) *
          (Matrix.transvection x y (v : v608917 p) *
        (Matrix.transvection x y (-1) * (Matrix.transvection y x 1 * Matrix.transvection x y
            (-1))))) := by
  rw [show Matrix.transvection x y (-1 : v608917 p) *
      (Matrix.transvection y x 1 * Matrix.transvection x y (-1)) =
      Matrix.transvection x y (-1) * (Matrix.transvection y x 1 *
          (Matrix.transvection x y (-1) * 1)) by rw [mul_one]]
  have w573381 : (v : v608917 p) * ((v⁻¹ : (v608917 p)ˣ) : v608917 p) = 1 := Units.mul_inv v
  refine Matrix.ext fun r l => ?_
  by_cases hrx : r = x
  · rw [hrx]
    simp only [Matrix.transvection_mul_apply_same, Matrix.transvection_mul_apply_of_ne _ _ _ _ hxy,
      Matrix.transvection_mul_apply_of_ne _ _ _ _ hxy.symm, Matrix.one_apply, w581503,
          Matrix.diagonal_apply]
    by_cases w246520 : l = x
    · rw [w246520]; simp [hxy.symm]
    · by_cases w331628 : l = y
      · rw [w331628]; simp [hxy, w573381]
      · simp [Ne.symm w246520, Ne.symm w331628]
  · by_cases w932241 : r = y
    · rw [w932241]
      simp only [Matrix.transvection_mul_apply_same,
          Matrix.transvection_mul_apply_of_ne _ _ _ _ hxy,
        Matrix.transvection_mul_apply_of_ne _ _ _ _ hxy.symm, Matrix.one_apply, w581503,
            Matrix.diagonal_apply]
      by_cases w246520 : l = x
      · rw [w246520]; simp [hxy.symm]
      · by_cases w331628 : l = y
        · rw [w331628]; simp [hxy, hxy.symm]
        · simp [Ne.symm w246520, Ne.symm w331628]
    · simp only [Matrix.transvection_mul_apply_of_ne _ _ _ _ hrx,
          Matrix.transvection_mul_apply_of_ne _ _ _ _ w932241,
        w581503, Matrix.diagonal_apply, Matrix.one_apply, hrx, w932241, ite_false]

section w746031

variable [NeZero p] {W : w080701.w630197 p} {n : ℕ} (ζ : w745122 W n) (ξ : w672285 W n)
  {ρ : Type} [Fintype ρ] [DecidableEq ρ] (b : ρ × Fin n → ℝ≥0)

def w746031 (M : Matrix ρ ρ (v608917 p)) : Prop :=
  IsUnit M.det ∧ ∀ E : ρ → w131897 → ZMod (p ^ n), w369767 (fun ω α => E α ω) → ξ E M b = ζ E b

def w948620 : Prop :=
  ∀ M : Matrix ρ ρ (v608917 p), w746031 ζ ξ b M →
      ∀ (Z : ρ → w131897 → ZMod (p ^ n)) (w : Matrix ρ ρ (v608917 p)),
    w369767 (fun ω α => Z α ω) → w012146 w → ξ Z (M * w) b = ξ Z w b

def w895814 : Prop :=
  ∀ (x y : ρ) (c : ℕ) (t : w080701.w702044 p), x ≠ y →
    (∀ m, w499190 (fun j => b (x, j)) (m + c) ≤ w499190 (fun j => b (y, j)) m) →
    ∀ E : ρ → w131897 → ZMod (p ^ n), w369767 (fun ω α => E α ω) →
      ξ E ((1 : Matrix ρ ρ (v608917 p)).updateRow x (Pi.single x (1 : v608917 p) +
        ((p : v608917 p) ^ c * WittVector.teichmuller p t) •
            (Pi.single y (1 : v608917 p) : ρ → v608917 p))) b = ζ E b

variable {ζ ξ b}

theorem w780083 (h : w606012 ζ ξ) : w746031 ζ ξ b 1 :=
  ⟨by simp, fun E hE => h.base E b hE⟩

theorem w746031.mul (hR : w948620 ζ ξ b) {M M' : Matrix ρ ρ (v608917 p)} (hM : w746031 ζ ξ b M)
    (hM' : w746031 ζ ξ b M') : w746031 ζ ξ b (M * M') :=
  ⟨by rw [Matrix.det_mul]; exact hM.1.mul hM'.1, fun E hE => by
    rw [hR M hM E M' hE (w008069 hM'.1)]; exact hM'.2 E hE⟩

theorem w746031.w135566 (h : w606012 ζ ξ) {M M' : Matrix ρ ρ (v608917 p)} (hM : w746031 ζ ξ b M)
    (w557112 : IsUnit M'.det)
    (hc : ∀ x y, (p : v608917 p) ^ n ∣ M x y - M' x y) : w746031 ζ ξ b M' :=
  ⟨w557112, fun E hE => (h.congr E M M' b hE (w008069 hM.1) hc).symm.trans (hM.2 E hE)⟩

theorem w190297 (hS : w895814 ζ ξ b) {x y : ρ} (hxy : x ≠ y)
    (hb : ∀ j, b (x, j) = b (y, j)) (c : ℕ)
    (t : w080701.w702044 p) : w746031 ζ ξ b (Matrix.transvection x y
        ((p : v608917 p) ^ c * WittVector.teichmuller p t)) := by
  refine ⟨by rw [Matrix.det_transvection_of_ne _ _ hxy]; exact isUnit_one, fun E hE => ?_⟩
  rw [w934001 hxy]
  exact hS x y c t hxy (fun m => by simp only [hb]; exact w543526 _ m c) E hE

theorem w013251 (h : w606012 ζ ξ) (hR : w948620 ζ ξ b) (hS : w895814 ζ ξ b)
    {x y : ρ}
    (hxy : x ≠ y) (hb : ∀ j, b (x, j) = b (y, j)) (s : v608917 p) :
        w746031 ζ ξ b (Matrix.transvection x y s) := by
  suffices key : ∀ d j, n ≤ j + d → ∀ s : v608917 p,
      w746031 ζ ξ b (Matrix.transvection x y ((p : v608917 p) ^ j * s)) by
    simpa using key n 0 (by omega) s
  intro d
  induction d with
  | zero =>
    intro j hj s
    refine (w780083 h).w135566 h (by rw [Matrix.det_transvection_of_ne _ _ hxy]; exact
                                          isUnit_one) fun r l => ?_
    have hdvd : (p : v608917 p) ^ n ∣ (p : v608917 p) ^ j * s := (pow_dvd_pow _ (by omega)).mul_right s
    simp only [Matrix.transvection, Matrix.add_apply, sub_add_cancel_left, Matrix.single_apply]
    split_ifs <;> simp [hdvd]
  | succ d ih =>
    intro j hj s
    obtain ⟨s', hs'⟩ := w415993.w640085
        (x := s - WittVector.teichmuller p (s.coeff 0)) (by
      rw [← WittVector.constantCoeff_apply, map_sub, WittVector.constantCoeff_apply,
          WittVector.constantCoeff_apply,
        WittVector.teichmuller_coeff_zero, sub_self])
    have hsplit : (p : v608917 p) ^ j * s =
        (p : v608917 p) ^ j * WittVector.teichmuller p (s.coeff 0) + (p : v608917 p) ^ (j + 1) * s' := by
      rw [pow_succ, mul_assoc, ← hs']; ring
    rw [hsplit, ← Matrix.transvection_mul_transvection_same _ _ hxy]
    exact (w190297 hS hxy hb j _).mul hR (ih (j + 1) (by omega) s')

theorem w727052 (h : w606012 ζ ξ) (hR : w948620 ζ ξ b) (hS : w895814 ζ ξ b) {x y : ρ}
    (hxy : x ≠ y) (hb : ∀ j, b (x, j) = b (y, j)) (v : (v608917 p)ˣ) :
        w746031 ζ ξ b (Matrix.diagonal (w581503 x y v)) := by
  have T := w013251 h hR hS hxy hb
  have T' := w013251 h hR hS hxy.symm fun j => (hb j).symm
  rw [w952833 hxy]
  exact (T _).mul hR ((T' _).mul hR ((T _).mul hR ((T _).mul hR ((T' _).mul hR (T _)))))

theorem w864372 (h : w606012 ζ ξ) (hR : w948620 ζ ξ b) {ι : Type} (s : Finset ι)
    (f : ι → ρ → v608917 p)
    (hf : ∀ k ∈ s, w746031 ζ ξ b (Matrix.diagonal (f k))) :
    w746031 ζ ξ b (Matrix.diagonal fun r => ∏ k ∈ s, f k r) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using w780083 h
  | insert k s hk ih =>
    simp_rw [Finset.prod_insert hk]
    rw [← Matrix.diagonal_mul_diagonal]
    exact (hf k (Finset.mem_insert_self k s)).mul hR
        (ih fun k' hk' => hf k' (Finset.mem_insert_of_mem hk'))

end w746031

section Points

variable [NeZero p] {W : w080701.w630197 p} {n : ℕ} {ζ : w745122 W n} {ξ : w672285 W n}

def w595648 {σ : Type} [Fintype σ] [DecidableEq σ] (κ : ℝ) (a : σ × Fin n → ℝ≥0) : ℝ :=
  ∑ β, ∑ j, ∑ j', (a (β, j) : ℝ) * w075803.v376252 σ n κ (β, j) (β, j') * a (β, j')

def w794764 {σ B : Type} (a : σ × Fin n → ℝ≥0) : (σ ⊕ B) × Fin n → ℝ≥0 :=
  fun q => Sum.elim (fun β => a (β, q.2)) (fun _ => 0) q.1

def w532126 {σ B : Type} (a : σ × Fin n → ℝ≥0) (t : ℝ≥0) : (σ ⊕ σ × B) × Fin n → ℝ≥0 :=
  fun q => Sum.elim (fun _ => 0) (fun r => t * a (r.1, q.2)) q.1

def w602653 {σ B : Type} [DecidableEq B] (a : σ × Fin n → ℝ≥0) (i : B) :
    (σ ⊕ σ × B) × Fin n → ℝ≥0 :=
  fun q => Sum.elim (fun β => a (β, q.2)) (fun r => if r.2 = i then a (r.1, q.2) else 0) q.1

theorem w960730 (w239453 : w736196 ξ) {A ρ : Type} [Fintype A] [DecidableEq A] [Fintype ρ]
    (Z : A → w131897 → ZMod (p ^ n)) (w : Matrix ρ A (v608917 p)) (w512847 : w369767 (fun ω α => Z α ω))
    (hw : w012146 w) :
    ξ Z w 0 = 0 := by
  have h0 : (0 : ρ × Fin n → ℝ≥0) = (0 : ℝ≥0) • (0 : ρ × Fin n → ℝ≥0) := (zero_smul _ _).symm
  calc ξ Z w 0 = ξ Z w ((0 : ℝ≥0) • 0) := congrArg (ξ Z w) h0
    _ = (0 : ℝ≥0) • ξ Z w 0 := w239453 Z w 0 0 w512847 hw
    _ = 0 := zero_smul' _

theorem w876213 (hsub : w516118 ξ) {A ρ τ : Type} [Fintype A] [DecidableEq A] [Fintype ρ]
    [Fintype τ]
    (Z : A → w131897 → ZMod (p ^ n)) {w w' : Matrix ρ A (v608917 p)} (e : τ ↪ ρ) {b : ρ × Fin n → ℝ≥0}
    (w512847 : w369767 (fun ω α => Z α ω)) (hw : w012146 w) (hw' : w012146 w')
    (hb : ∀ q, q.1 ∉ Set.range e → b q = 0)
    (w908846 : ∀ t, w (e t) = w' (e t)) : ξ Z w b = ξ Z w' b := by
  have w387345 : w.submatrix e id = w'.submatrix e id := Matrix.ext fun t l => congrFun (w908846 t) l
  exact (hsub Z w e b w512847 hw hb).trans ((congrArg (fun M => ξ Z M _) w387345).trans
      (hsub Z w' e b w512847 hw' hb).symm)

theorem w523017 (h : w606012 ζ ξ) (hsub : w516118 ξ) {σ B : Type} [Fintype σ] [DecidableEq σ]
    [Fintype B]
    [DecidableEq B] (E : σ → w131897 → ZMod (p ^ n)) (V : B → w131897 → ZMod (p ^ n))
        (hE : w369767 (fun ω α => E α ω))
    (w736808 : w369767 (fun ω α => Sum.elim E V α ω)) {d : σ → v608917 p} {g : B → v608917 p}
    (hd : ∀ β, IsUnit (d β))
    (hg : ∀ r, IsUnit (g r)) (a : σ × Fin n → ℝ≥0) :
    ξ (Sum.elim E V) (Matrix.diagonal (Sum.elim d g)) (w794764 a) =
        ξ E (Matrix.diagonal d) a := by
  have w375690 : ∀ r, IsUnit (Sum.elim d g r) := fun r => by rcases r with β | r; exacts [hd β, hg r]
  refine (hsub (Sum.elim E V) _ (Function.Embedding.inl) _ w736808 (w034562 w375690)
      (fun q hq => by
    rcases q with ⟨β | r, j⟩
    · exact absurd ⟨β, rfl⟩ hq
    · rfl)).trans ?_
  set L : Matrix σ (σ ⊕ B) ℤ := Matrix.of fun β x => if x = Sum.inl β then 1 else 0
  have hLE : ∀ β ω, ∑ x, (L β x : ZMod (p ^ n)) * Sum.elim E V x ω = E β ω := by
    intro β ω
    simp [L]
  have hLU : w369767 (fun ω β => ∑ x, (L β x : ZMod (p ^ n)) * Sum.elim E V x ω) := by
    simp only [hLE]; exact hE
  have w275348 := h.pull (Sum.elim E V) L (Matrix.diagonal d) a w736808 hLU (w034562 hd)
  simp only [hLE] at w275348
  refine (Eq.trans ?_ w275348.symm)
  congr 1
  refine Matrix.ext fun β x => ?_
  rcases x with β' | r
  · by_cases hβ : β = β' <;> simp [L, Matrix.diagonal_apply, hβ, Matrix.mul_apply]
  · simp [L, Matrix.diagonal_apply, Matrix.mul_apply]

theorem w211882 {ρ : Type} [Fintype ρ] [DecidableEq ρ] (κ : ℝ) (c : ρ × Fin n → ℝ≥0) :
    ∑ x, ∑ y, (c x : ℝ) * w075803.v376252 ρ n κ x y * c y =
      ∑ r, ∑ j, ∑ j', (c (r, j) : ℝ) * w075803.v376252 ρ n κ (r, j) (r, j') * c (r, j') := by
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun j _ => ?_
  rw [Fintype.sum_prod_type, Fintype.sum_eq_single r fun r' hr' =>
    Finset.sum_eq_zero fun j' _ => by simp [w075803.v376252, Ne.symm hr']]

theorem w615674 {σ : Type} [Fintype σ] [DecidableEq σ] (κ : ℝ) (a : σ × Fin n → ℝ≥0)
    (N : ℕ) (t : ℝ≥0) :
    ∑ x, ∑ y, (w532126 (B := Fin N) a t x : ℝ) * w075803.v376252 (σ ⊕ σ × Fin N) n κ x y *
      w532126 (B := Fin N) a t y = (t : ℝ) ^ 2 * N * w595648 κ a := by
  rw [w211882, Fintype.sum_sum_type, Fintype.sum_prod_type]
  simp [w532126, w595648, w075803.v376252, Finset.mul_sum]
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
      Finset.sum_congr rfl fun _ _ => ?_
  ring

omit [NeZero p] in
theorem w525419 {ρ : Type} [DecidableEq ρ] {f f' : ρ → v608917 p} {r : ρ} (h : f r = f' r) :
    Matrix.diagonal f r = Matrix.diagonal f' r := by
  funext l
  simp only [Matrix.diagonal_apply, h]

theorem w793047 (x y : ℝ) : (x + y) ^ 2 ≤ 2 * (x ^ 2 + y ^ 2) := by
  nlinarith [sq_nonneg (x - y)]

theorem w999721 {κ : ℝ} (h : w606012 ζ ξ) (w081924 : w534652 ξ) (w239453 : w736196 ξ)
    (hsub : w516118 ξ)
    (w156420 : w046421 ξ κ) (hR : ∀ {ρ : Type} [Fintype ρ] [DecidableEq ρ] (b : ρ × Fin n → ℝ≥0),
        w948620 ζ ξ b)
    (hS : ∀ {ρ : Type} [Fintype ρ] [DecidableEq ρ] (b : ρ × Fin n → ℝ≥0), w895814 ζ ξ b)
    {σ : Type} [Fintype σ] [DecidableEq σ] (E : σ → w131897 → ZMod (p ^ n)) (a : σ × Fin n → ℝ≥0)
    {u : σ → v608917 p}
    (hE : w369767 (fun ω α => E α ω)) (hu : ∀ β, IsUnit (u β)) (N : ℕ) (hN : 0 < N) :
    dist (ξ E (Matrix.diagonal u) a) (ζ E a) ^ 2 ≤ 4 * w595648 κ a / N := by
  classical
  obtain ⟨V, hV, -, -⟩ := h.w215328 (B := σ × Fin N) E E hE hE
  set g : σ × Fin N → v608917 p := fun r => (((hu r.1).unit⁻¹ : (v608917 p)ˣ) : v608917 p) with w697879
  have hg : ∀ r, IsUnit (g r) := fun r => Units.isUnit _
  have hUf : w012146 (Matrix.diagonal (Sum.elim u g)) :=
    w034562 fun r => by rcases r with β | r; exacts [hu β, hg r]
  have h1f : w012146 (1 : Matrix (σ ⊕ σ × Fin N) (σ ⊕ σ × Fin N) (v608917 p)) :=
      w008069 (by simp)
  have w313408 : ∀ i, ξ (Sum.elim E V) (Matrix.diagonal (Sum.elim u g)) (w602653 a i) =
      ξ (Sum.elim E V) 1 (w602653 a i) := by
    intro i
    have hk := w864372 (b := w602653 a i) h (hR _) Finset.univ
      (fun β => w581503 (Sum.inl β) (Sum.inr (β, i)) (hu β).unit)
      (fun β _ => w727052 h (hR _) (hS _) Sum.inl_ne_inr (fun j => by simp [w602653]) _)
    refine (w876213 hsub _ (Function.Embedding.sumMap (Function.Embedding.refl σ)
      (Function.Embedding.sectL σ i)) hV hUf (w008069 hk.1) ?_ ?_).trans
      ((hk.2 _ hV).trans (h.base _ _ hV).symm)
    · rintro ⟨β | ⟨β, i'⟩, j⟩ hq
      · exact absurd ⟨Sum.inl β, rfl⟩ hq
      · by_cases hi : i' = i
        · subst hi; exact absurd ⟨Sum.inr β, rfl⟩ hq
        · simp [w602653, hi]
    · rintro (β | β) <;> refine w525419 ?_ <;>
        simp [w581503, Finset.prod_ite_eq, w697879, Function.Embedding.sumMap]
  have w264725 : ∀ s : Finset (Fin N), ξ (Sum.elim E V) (Matrix.diagonal (Sum.elim u g))
      (∑ i ∈ s, w602653 a i) =
      ξ (Sum.elim E V) 1 (∑ i ∈ s, w602653 a i) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      exact (w960730 w239453 _ _ hV hUf).trans (w960730 w239453 _ _ hV h1f).symm
    | insert i s hi ih =>
      simp only [Finset.sum_insert hi]
      exact (w081924 _ _ _ _ hV hUf).trans ((congrArg₂ (· ⊞₂ ·) (w313408 i) ih).trans
          (w081924 _ _ _ _ hV h1f).symm)
  have w850081 : ((N : ℝ≥0)⁻¹) • ∑ i : Fin N, w602653 a i =
      w794764 a + w532126 (B := Fin N) a (N : ℝ≥0)⁻¹ := by
    funext q
    rcases q with ⟨β | ⟨β, i'⟩, j⟩
    · simp [w602653, w794764, w532126, Finset.sum_apply]
      exact inv_mul_cancel_left₀ (Nat.cast_ne_zero.2 hN.ne') _
    · simp [w602653, w794764, w532126, Finset.sum_apply]
  have heq : ξ (Sum.elim E V) (Matrix.diagonal (Sum.elim u g))
      (w794764 a + w532126 (B := Fin N) a (N : ℝ≥0)⁻¹) =
      ξ (Sum.elim E V) 1 (w794764 a + w532126 (B := Fin N) a (N : ℝ≥0)⁻¹) := by
    rw [← w850081]
    exact (w239453 _ _ _ _ hV hUf).trans ((congrArg _ (w264725 Finset.univ)).trans
        (w239453 _ _ _ _ hV h1f).symm)
  have w046396 : ξ (Sum.elim E V) (Matrix.diagonal (Sum.elim u g)) (w794764 a) ⊞₂
        ξ (Sum.elim E V) (Matrix.diagonal (Sum.elim u g)) (w532126 (B := Fin N) a (N : ℝ≥0)⁻¹) =
      ξ (Sum.elim E V) 1 (w794764 a) ⊞₂ ξ (Sum.elim E V) 1
          (w532126 (B := Fin N) a (N : ℝ≥0)⁻¹) :=
    (w081924 _ _ _ _ hV hUf).symm.trans (heq.trans (w081924 _ _ _ _ hV h1f))
  have hX := w523017 h hsub E V hE hV hu hg a
  have h1 : (1 : Matrix (σ ⊕ σ × Fin N) (σ ⊕ σ × Fin N) (v608917 p)) =
      Matrix.diagonal (Sum.elim (fun _ : σ => (1 : v608917 p)) fun _ : σ × Fin N => 1) := by
    rw [← Matrix.diagonal_one]
    congr 1
    funext r
    rcases r with β | r <;> rfl
  have hY : ξ (Sum.elim E V) 1 (w794764 a) = ζ E a :=
    (congrArg (fun M => ξ (Sum.elim E V) M (w794764 a)) h1).trans
      ((w523017 h hsub E V hE hV (fun _ => isUnit_one) (fun _ => isUnit_one) a).trans
        (by rw [Matrix.diagonal_one]; exact h.base E a hE))
  have hm : ∀ w : Matrix (σ ⊕ σ × Fin N) (σ ⊕ σ × Fin N) (v608917 p), w012146 w →
      w225675 (ξ (Sum.elim E V) w (w532126 (B := Fin N) a (N : ℝ≥0)⁻¹)) ^ 2 =
              1 / N * w595648 κ a := by
    intro w hw
    rw [← w539883.w206583]
    refine (w156420 _ _ _ _ hV hw).trans ((w615674 κ a N _).trans ?_)
    have w271105 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hN.ne'
    push_cast
    field_simp
  have hXY : dist (ξ E (Matrix.diagonal u) a) (ζ E a) ≤
      w225675 (ξ (Sum.elim E V) (Matrix.diagonal (Sum.elim u g))
              (w532126 (B := Fin N) a (N : ℝ≥0)⁻¹)) +
        w225675 (ξ (Sum.elim E V) 1 (w532126 (B := Fin N) a (N : ℝ≥0)⁻¹)) := by
    rw [← hX, ← hY]
    refine (dist_triangle _ (ξ (Sum.elim E V) (Matrix.diagonal (Sum.elim u g)) (w794764 a) ⊞₂
      ξ (Sum.elim E V) (Matrix.diagonal (Sum.elim u g))
          (w532126 (B := Fin N) a (N : ℝ≥0)⁻¹)) _).trans ?_
    rw [w809199, w046396, dist_comm, w809199]
  calc dist (ξ E (Matrix.diagonal u) a) (ζ E a) ^ 2
      ≤ (w225675 (ξ (Sum.elim E V) (Matrix.diagonal (Sum.elim u g))
          (w532126 (B := Fin N) a (N : ℝ≥0)⁻¹)) +
          w225675 (ξ (Sum.elim E V) 1 (w532126 (B := Fin N) a (N : ℝ≥0)⁻¹))) ^ 2 :=
        pow_le_pow_left₀ dist_nonneg hXY 2
    _ ≤ 2 * (w225675 (ξ (Sum.elim E V) (Matrix.diagonal (Sum.elim u g))
        (w532126 (B := Fin N) a (N : ℝ≥0)⁻¹)) ^ 2 +
          w225675 (ξ (Sum.elim E V) 1 (w532126 (B := Fin N) a (N : ℝ≥0)⁻¹)) ^ 2) :=
                  w793047 _ _
    _ = 4 * w595648 κ a / N := by
      rw [hm _ hUf, hm _ h1f]
      ring

end Points

end w413537

open w413537 in
theorem w649031 : w413537 := by
  intro w188591 w001722 hSub w501723 w377618 hTU hTS p _ _ W n ζ ξ κ hn hp2 hex w796801 hT σ _ _ E a u hE hu1
  obtain ⟨hAdd, w946861⟩ := w001722 w188591 p W n ζ ξ κ hn hp2 hex w796801 hT
  have key := fun (N : ℕ) (hN : 0 < N) =>
      w999721 w796801 hAdd w946861 (hSub w188591 p W n ζ ξ κ hn hp2 hex w796801 hT)
    (w501723 w188591 p W n ζ ξ κ hn hp2 hex w796801 hT) 
    (fun b M hM Z w w512847 hw => w377618 w188591 p W n ζ ξ κ hn hp2 hex w796801 hT M b hM.1 hM.2 Z w w512847 hw)
    (fun b x y c t hxy hl E' w745764 => hTS w188591 w377618 hTU p W n ζ ξ κ hn hp2 hex w796801 hT E' b x y c t
        hxy w745764 hl)
    E a hE (fun β => w117545 (hu1 β)) N hN
  refine eq_of_dist_eq_zero (le_antisymm (not_lt.1 fun hpos => ?_) dist_nonneg)
  obtain ⟨N, hN⟩ := exists_nat_gt (4 * w595648 κ a / dist (ξ E (Matrix.diagonal u) a) (ζ E a) ^ 2)
  have h1 := key (N + 1) N.succ_pos
  have w469865 : 0 < dist (ξ E (Matrix.diagonal u) a) (ζ E a) ^ 2 := by positivity
  rw [div_lt_iff₀ w469865] at hN
  rw [le_div_iff₀ (by positivity)] at h1
  push_cast at h1
  nlinarith

end w439130.w906888.w565755.v249888
