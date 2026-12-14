import P.M33250

noncomputable section

open MvPolynomial w439130.V.w052580

namespace w439130.w772194.v795747.w337283

variable {k K : Type} [Field k] [Field K] [Algebra k K] {Y : v827334 k K} {b : Fin (Y.M + 1)}
  {q : PrimeSpectrum (Y.w667821 b)}

theorem w754980 {u w : K} (hu : u ∈ Y.w461946 b q) (hw : w ∈ Y.w461946 b q) :
    u + w ∈ Y.w461946 b q :=
  (w852357 Y b q).add_mem hu hw

theorem w863986 {u w : K} (hu : u ∈ Y.w461946 b q) (hw : w ∈ Y.w461946 b q) :
    u * w ∈ Y.w461946 b q :=
  (w852357 Y b q).mul_mem hu hw

theorem w028028 : (1 : K) ∈ Y.w461946 b q :=
  (w852357 Y b q).one_mem

theorem w702277 : (0 : K) ∈ Y.w461946 b q :=
  (w852357 Y b q).zero_mem

theorem w299222 {ι : Type} (s : Finset ι) {f : ι → K} (hf : ∀ i ∈ s, f i ∈ Y.w461946 b q) :
    ∑ i ∈ s, f i ∈ Y.w461946 b q :=
  (w852357 Y b q).sum_mem hf

theorem w988073 {ι : Type} (s : Finset ι) {f : ι → K} (hf : ∀ i ∈ s, f i ∈ Y.w461946 b q) :
    ∏ i ∈ s, f i ∈ Y.w461946 b q :=
  (w852357 Y b q).prod_mem hf

theorem w526062 {u : K} (hu : u ∈ Y.w461946 b q) (m : ℕ) : u ^ m ∈ Y.w461946 b q :=
  (w852357 Y b q).pow_mem hu m

open Classical in
def w332602 (ψ : w852357 Y b q →+* ℂ) (w : K) : ℂ :=
  if h : w ∈ Y.w461946 b q then ψ ⟨w, h⟩ else 0

variable (ψ : w852357 Y b q →+* ℂ)

theorem w293499 {w : K} (h : w ∈ Y.w461946 b q) : w332602 ψ w = ψ ⟨w, h⟩ := by
  classical
  simp only [w332602]
  exact dite_eq_left h

theorem w947818 {u w : K} (hu : u ∈ Y.w461946 b q) (hw : w ∈ Y.w461946 b q) :
    w332602 ψ (u + w) = w332602 ψ u + w332602 ψ w := by
  rw [w293499 ψ (w754980 hu hw), w293499 ψ hu, w293499 ψ hw, ← map_add]
  rfl

theorem w708117 {u w : K} (hu : u ∈ Y.w461946 b q) (hw : w ∈ Y.w461946 b q) :
    w332602 ψ (u * w) = w332602 ψ u * w332602 ψ w := by
  rw [w293499 ψ (w863986 hu hw), w293499 ψ hu, w293499 ψ hw, ← map_mul]
  rfl

theorem w615654 : w332602 ψ 1 = 1 := by
  rw [w293499 ψ w028028, ← map_one ψ]
  rfl

theorem w801865 : w332602 ψ 0 = 0 := by
  rw [w293499 ψ w702277, ← map_zero ψ]
  rfl

theorem w773491 {ι : Type} (s : Finset ι) {f : ι → K} (hf : ∀ i ∈ s, f i ∈ Y.w461946 b q) :
    w332602 ψ (∑ i ∈ s, f i) = ∑ i ∈ s, w332602 ψ (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using w801865 ψ
  | insert j s hj ih =>
    have hs : ∀ i ∈ s, f i ∈ Y.w461946 b q := fun i hi => hf i (Finset.mem_insert_of_mem hi)
    rw [Finset.sum_insert hj, Finset.sum_insert hj,
      w947818 ψ (hf j (Finset.mem_insert_self j s)) (w299222 s hs), ih hs]

theorem w209934 {ι : Type} (s : Finset ι) {f : ι → K} (hf : ∀ i ∈ s, f i ∈ Y.w461946 b q) :
    w332602 ψ (∏ i ∈ s, f i) = ∏ i ∈ s, w332602 ψ (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using w615654 ψ
  | insert j s hj ih =>
    have hs : ∀ i ∈ s, f i ∈ Y.w461946 b q := fun i hi => hf i (Finset.mem_insert_of_mem hi)
    rw [Finset.prod_insert hj, Finset.prod_insert hj,
      w708117 ψ (hf j (Finset.mem_insert_self j s)) (w988073 s hs), ih hs]

theorem w194566 {u : K} (hu : u ∈ Y.w461946 b q) (m : ℕ) :
    w332602 ψ (u ^ m) = w332602 ψ u ^ m := by
  rw [w293499 ψ (w526062 hu m), w293499 ψ hu, ← map_pow]
  rfl

theorem w401092 [Algebra k ℂ] {φ : Y.w667821 b →ₐ[k] ℂ}
    (hψ : ∀ w : Y.w667821 b, ψ ⟨w, w175805 Y b q w.2⟩ = φ w) (w : Y.w667821 b) :
    w332602 ψ w = φ w := by
  rw [w293499 ψ (w175805 Y b q w.2), hψ]

def w997783 (y : K) : w849910 k K →ₗ[K] K where
  toFun w := w063778 w y
  map_add' u w := by
    simp only [w063778, Prod.fst_add, Prod.snd_add, Derivation.add_apply]
    ring
  map_smul' c w := by
    simp only [w063778, Prod.smul_fst, Prod.smul_snd, Derivation.smul_apply, smul_eq_mul,
      RingHom.id_apply]
    ring

theorem w860956 (y : K) (w : w849910 k K) : w997783 y w = w063778 w y := rfl

theorem w701253 {J : Submodule (Y.w667821 b) K} {w : w849910 k K} :
    w ∈ w714957 Y b J ↔ (∀ a ∈ Y.w667821 b, w.1 a ∈ Y.w667821 b) ∧ (∀ h ∈ J, w.1 h ∈ J) ∧
      w.2 + w.1 (Y.x b) / Y.x b ∈ Y.w667821 b :=
  Iff.rfl

theorem w639989 {N : Submodule (Y.w667821 b) (w849910 k K)}
    {ω : Module.Dual K (w849910 k K)} : ω ∈ w865887 Y b N ↔ ∀ w ∈ N, ω w ∈ Y.w667821 b :=
  Iff.rfl

theorem w054841 {J : Submodule (Y.w667821 b) K} {w : w849910 k K}
    (hw : w ∈ w714957 Y b J) (l : Fin (Y.M + 1)) : w063778 w (Y.x l) / Y.x b ∈ Y.w667821 b := by
  obtain ⟨h1, -, h3⟩ := w701253.mp hw
  have hb := Y.x_ne b
  have key : w063778 w (Y.x l) / Y.x b =
      w.1 (Y.x l / Y.x b) + Y.x l / Y.x b * (w.2 + w.1 (Y.x b) / Y.x b) := by
    rw [Derivation.leibniz_div]
    simp only [w063778, smul_eq_mul]
    field_simp
    ring
  rw [key]
  exact add_mem (h1 _ (w834210 Y b l)) (mul_mem (w834210 Y b l) h3)

theorem w438860 {s : ℕ} {f : Fin s → K} {u : K}
    (hu : u ∈ Submodule.span (Y.w667821 b) (Set.range f)) :
    ∃ r : Fin s → Y.w667821 b, u = ∑ j, (r j : K) * f j := by
  obtain ⟨r, hr⟩ := (Submodule.mem_span_range_iff_exists_fun (Y.w667821 b)).mp hu
  exact ⟨r, by rw [← hr]; rfl⟩

theorem w727767 {s : ℕ} {f : Fin s → K} (hf : ∀ j, f j ∈ Y.w667821 b)
    (h0 : ∀ j, w332602 ψ (f j) = 0) {u : K} (hu : u ∈ Submodule.span (Y.w667821 b) (Set.range f)) :
    w332602 ψ u = 0 := by
  obtain ⟨r, rfl⟩ := w438860 hu
  have hm : ∀ j, (r j : K) ∈ Y.w461946 b q := fun j => w175805 Y b q (r j).2
  have hf' : ∀ j, f j ∈ Y.w461946 b q := fun j => w175805 Y b q (hf j)
  rw [w773491 ψ _ fun j _ => w863986 (hm j) (hf' j)]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [w708117 ψ (hm j) (hf' j), h0 j, mul_zero]

end w439130.w772194.v795747.w337283
