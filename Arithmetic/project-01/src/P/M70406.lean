module
public import P.M62282

@[expose] public section

noncomputable section

namespace w439130.w611278.w808686

open MvPolynomial w439130.v587466 w439130.w611278

variable {R K ι : Type} [CommRing R] [Field K] [Algebra R K]

def w405588 (R : Type) [CommRing R] [Algebra R K] [Fintype ι] (y : ι → K) (m : ℕ) (v : (Fin m → ι) → K) : Prop :=
  ∀ b : (Fin m → ι) → R, ∑ γ, algebraMap R K (b γ) * w383236 y γ = 0 → ∑ γ, algebraMap R K (b γ) * v γ = 0

abbrev w718652 (B : Type) [CommRing B] [Algebra B K] (y : ι → K) {m : ℕ} (γ : Fin m → ι) : w189907 B y m :=
  ⟨w383236 y γ, w378628 B y γ⟩

theorem w451074 (B : Type) [CommRing B] [Algebra B K] (y : ι → K) (m : ℕ) :
    w189907 B y m ≤ Submodule.span B (Set.range (w383236 (m := m) y)) := by
  induction m with
  | zero =>
    rw [w189907, pow_zero, Submodule.one_eq_span]
    refine Submodule.span_mono ?_
    rintro _ rfl
    exact ⟨Fin.elim0, by simp [w383236]⟩
  | succ m ih =>
    rw [w189907, pow_succ]
    refine (mul_le_mul' ih le_rfl).trans ?_
    rw [Submodule.span_mul_span]
    refine Submodule.span_le.2 ?_
    rintro _ ⟨_, ⟨β, rfl⟩, _, ⟨a, rfl⟩, rfl⟩
    exact Submodule.subset_span ⟨Fin.snoc β a, by simp [w383236, Fin.prod_univ_castSucc]⟩

theorem w241500 (B : Type) [CommRing B] [Algebra B K] [Fintype ι] (y : ι → K) (m : ℕ)
    [Module.Projective B (w189907 B y m)] :
    ∃ s : w189907 B y m →ₗ[B] ((Fin m → ι) → B), ∀ u, ∑ γ, s u γ • w718652 B y γ = u := by
  let f := Fintype.linearCombination B (fun γ : Fin m → ι => w718652 B y γ)
  have hf : Function.Surjective f := by
    rintro ⟨u, hu⟩
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun B).1 (w451074 B y m hu)
    refine ⟨c, Subtype.ext ?_⟩
    simpa [f, Fintype.linearCombination_apply] using hc
  obtain ⟨s, hs⟩ := Module.projective_lifting_property f LinearMap.id hf
  exact ⟨s, fun u => by simpa [f, Fintype.linearCombination_apply] using LinearMap.congr_fun hs u⟩

omit [Algebra R K] in
theorem w808599 [Algebra R K] {α : Type} [Fintype α]
    (hinj : Function.Injective (algebraMap R K)) {h : R} (hh : h ≠ 0) (f : α → v108557 K h) :
    ∃ (e : ℕ) (r : α → R), ∀ a, algebraMap R K (r a) = algebraMap R K h ^ e * f a := by
  have := w407581 hinj hh
  obtain ⟨⟨_, e, rfl⟩, he⟩ := IsLocalization.exist_integer_multiples (Submonoid.powers h) Finset.univ f
  choose r hr using fun a => he a (Finset.mem_univ a)
  exact ⟨e, r, fun a => by simpa [Algebra.smul_def] using congrArg Subtype.val (hr a)⟩

theorem w405588.v108557 [Fintype ι] (hinj : Function.Injective (algebraMap R K)) {h : R} (hh : h ≠ 0) {y : ι → K}
    {m : ℕ} {v : (Fin m → ι) → K} (w573381 : w405588 R y m v) (b : (Fin m → ι) → v108557 K h)
    (hb : ∑ γ, (b γ : K) * w383236 y γ = 0) : ∑ γ, (b γ : K) * v γ = 0 := by
  obtain ⟨e, r, hr⟩ := w808599 hinj hh b
  have hK : algebraMap R K h ^ e ≠ 0 := pow_ne_zero _ fun e => hh (hinj (by rw [e, map_zero]))
  have h1 := w573381 r (by simp_rw [hr, mul_assoc, ← Finset.mul_sum, hb, mul_zero])
  simp_rw [hr, mul_assoc, ← Finset.mul_sum] at h1
  exact (mul_eq_zero.1 h1).resolve_left hK

def w223892 {B : Type} [CommRing B] [Algebra R B] [Algebra B K] [Fintype ι] {y : ι → K} {m : ℕ}
    (s : w189907 B y m →ₗ[B] ((Fin m → ι) → B)) (v : (Fin m → ι) → R) : w189907 B y m →ₗ[B] B :=
  ∑ δ, algebraMap R B (v δ) • (LinearMap.proj δ ∘ₗ s)

omit [Algebra R K] in
theorem w195042 {B : Type} [CommRing B] [Algebra R B] [Algebra B K] [Fintype ι] {y : ι → K}
    {m : ℕ} (s : w189907 B y m →ₗ[B] ((Fin m → ι) → B)) (v : (Fin m → ι) → R) (u : w189907 B y m) :
    w223892 s v u = ∑ δ, algebraMap R B (v δ) * s u δ := by
  simp [w223892, LinearMap.sum_apply, Algebra.smul_def]

theorem w984736 [Fintype ι] (hinj : Function.Injective (algebraMap R K)) {h : R} (hh : h ≠ 0)
    {y : ι → K} {m : ℕ} {s : w189907 (v108557 K h) y m →ₗ[v108557 K h] ((Fin m → ι) → v108557 K h)}
    (hs : ∀ u, ∑ γ, s u γ • w718652 (v108557 K h) y γ = u) {v : (Fin m → ι) → R}
    (w573381 : w405588 R y m fun γ => algebraMap R K (v γ)) (γ : Fin m → ι) :
    w223892 s v (w718652 (v108557 K h) y γ) = algebraMap R _ (v γ) := by
  classical
  set x := s (w718652 (v108557 K h) y γ) with hx
  have h1 : ∑ δ, (x δ : K) * w383236 y δ = w383236 y γ := by
    have := congrArg Subtype.val (hs (w718652 (v108557 K h) y γ))
    simpa [Algebra.smul_def] using this
  have h2 := w573381.v108557 hinj hh (x - Pi.single γ 1) (by
    simp [sub_mul, Finset.sum_sub_distrib, h1, Pi.single_apply, apply_ite (fun z : v108557 K h => (z : K))])
  apply Subtype.ext
  rw [w195042]
  have h3 : ∀ δ, (((x - Pi.single γ (1 : v108557 K h)) : (Fin m → ι) → v108557 K h) δ : K) =
      x δ - if δ = γ then 1 else 0 := by
    intro δ
    by_cases e : δ = γ <;> simp [e]
  simp only [h3, sub_mul, Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true, sub_eq_zero] at h2
  simpa [mul_comm] using h2

theorem w350650 {B : Type} [CommRing B] [Algebra B K] [Fintype ι] {y : ι → K} {m : ℕ}
    {s : w189907 B y m →ₗ[B] ((Fin m → ι) → B)} (hs : ∀ u, ∑ γ, s u γ • w718652 B y γ = u)
    {φ ψ : w189907 B y m →ₗ[B] B} (h : ∀ γ, φ (w718652 B y γ) = ψ (w718652 B y γ)) : φ = ψ := by
  ext u
  rw [← hs u, map_sum, map_sum]
  simp_rw [map_smul, h]

theorem w003093 [Fintype ι] (hinj : Function.Injective (algebraMap R K)) {h : R} (hh : h ≠ 0)
    {y : ι → K} {m n : ℕ} (F : Fin n → (Fin m → ι) → R)
    (hF : ∀ j, w405588 R y m fun γ => algebraMap R K (F j γ))
    (hgen : ∀ a : (Fin m → ι) → v108557 K h,
      (∀ b : (Fin m → ι) → v108557 K h, ∑ γ, (b γ : K) * w383236 y γ = 0 → ∑ γ, (b γ : K) * a γ = 0) →
        ∃ z : Fin n → v108557 K h, ∀ γ, (a γ : K) = ∑ j, (z j : K) * algebraMap R K (F j γ))
    [Module.Projective (v108557 K h) (w189907 (v108557 K h) y m)] :
    ∃ l : Fin n → w189907 (v108557 K h) y m →ₗ[v108557 K h] v108557 K h,
      (∀ j γ, l j (w718652 (v108557 K h) y γ) = algebraMap R (v108557 K h) (F j γ)) ∧
      ∃ t : Fin n → w189907 (v108557 K h) y m, ∀ u, u = ∑ j, l j u • t j := by
  obtain ⟨s, hs⟩ := w241500 (v108557 K h) y m
  have hl : ∀ j γ, w223892 s (F j) (w718652 (v108557 K h) y γ) = algebraMap R (v108557 K h) (F j γ) :=
    fun j γ => w984736 hinj hh hs (hF j) γ
  refine ⟨fun j => w223892 s (F j), hl, ?_⟩
  have w721131 : ∀ γ, ∃ z : Fin n → v108557 K h, ∀ δ,
      (s (w718652 (v108557 K h) y δ) γ : K) = ∑ j, (z j : K) * algebraMap R K (F j δ) := by
    intro γ
    refine hgen (fun δ => s (w718652 (v108557 K h) y δ) γ) fun b hb => ?_
    have h0 : ∑ δ, b δ • w718652 (v108557 K h) y δ = 0 :=
      Subtype.ext (by simpa [Algebra.smul_def] using hb)
    have h1 : ∑ δ, b δ * s (w718652 (v108557 K h) y δ) γ = 0 := by
      have := congrArg (fun u => s u γ) h0
      simpa only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, map_zero,
        Pi.zero_apply] using this
    exact_mod_cast congrArg Subtype.val h1
  choose z hz using w721131
  refine ⟨fun j => ∑ γ, z γ j • w718652 (v108557 K h) y γ, fun u => ?_⟩
  have key : ∀ γ, s u γ = ∑ j, z γ j * w223892 s (F j) u := by
    intro γ
    have e := w350650 hs (φ := LinearMap.proj γ ∘ₗ s)
      (ψ := ∑ j, z γ j • w223892 s (F j)) fun δ => by
        rw [LinearMap.comp_apply, LinearMap.proj_apply, LinearMap.sum_apply]
        simp_rw [LinearMap.smul_apply, hl, smul_eq_mul]
        apply Subtype.ext
        rw [hz γ δ]
        push_cast
        rfl
    simpa using LinearMap.congr_fun e u
  conv_lhs => rw [← hs u]
  simp_rw [key, Finset.smul_sum, Finset.sum_smul, smul_smul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun γ _ => by rw [mul_comm]

end w439130.w611278.w808686
