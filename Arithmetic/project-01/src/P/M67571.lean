import P.M13217

namespace w595962

open Matrix w217432 w239205 w239205.T w123946 w242173.K w892023 w892023.J w892023.J.w672824 w357067 w357067.w664428
open w521204 (v381367 w757262 w582664)
open scoped ComplexOrder

variable {g : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ} {K : w870640} {e : w340002 →+* ℂ}

private theorem w685774 {A : Type} [AddCommGroup A] {j : V (Fin g) →+ A} {σ : RingAut ℂ}
    {φ : w217432.v050344 (e '' K) →* Module.End ℤ A} (h : w950745 Ω j φ) (hσ : ∀ z ∈ K, σ (e z) = e z) :
    ∃ (H : Matrix (Fin g) (Fin g) ℂ) (B : LinearMap.BilinForm ℝ (V (Fin g))), H.PosSemidef ∧
      (∀ a b, B a b = (v229546 H (w443008 Ω a) (w443008 Ω b)).im) ∧ w672824.Int j B ∧ w682678 j φ B σ := by
  classical
  obtain ⟨P, hP⟩ := h.sg.w867373
  obtain ⟨m, m0, hm⟩ := h.ker.2
  let Λ : AddSubgroup (Fin g → ℂ) := j.ker.map P.toLinearEquiv.toLinearMap.toAddMonoidHom
  have lt : v885827 Λ := by
    refine ⟨discreteTopology_iff_isOpen_singleton_zero.2 ?_, eq_top_iff.2 fun z _ => ?_⟩
    · convert (Metric.isOpen_ball (x := 0) (ε := 1)).preimage
        (P.symm.continuous.comp (continuous_subtype_val (p := (· ∈ Λ)))) using 1
      ext ⟨_, a, ha, rfl⟩
      obtain ⟨l, rfl⟩ := w987175.w803498 (h.ker.1 ha)
      simp only [Set.mem_singleton_iff, Set.mem_preimage, Function.comp_apply, mem_ball_zero_iff,
        Subtype.ext_iff]
      change P (w502884 l) = 0 ↔ ‖P.symm (P (w502884 l))‖ < 1
      rw [P.symm_apply_apply, map_eq_zero_iff P P.injective]
      refine ⟨fun e => by simp [e], fun e => ?_⟩
      have k : ∀ x : ℤ, ‖(x : ℝ)‖ < 1 → (x : ℝ) = 0 := fun x hx => by
        rw [Real.norm_eq_abs] at hx
        exact_mod_cast Int.abs_lt_one_iff.1 (by exact_mod_cast hx)
      exact Prod.ext (funext fun i => k _ (((norm_le_pi_norm _ i).trans (norm_fst_le _)).trans_lt e))
        (funext fun i => k _ (((norm_le_pi_norm _ i).trans (norm_snd_le _)).trans_lt e))
    · obtain ⟨a, rfl⟩ := P.surjective z
      rw [← (v381367 g).sum_repr a, map_sum]
      refine sum_mem fun i _ => ?_
      rw [← inv_smul_smul₀ (Nat.cast_ne_zero.2 m0 : (m : ℝ) ≠ 0) (v381367 g i), map_smul, map_smul,
        Nat.cast_smul_eq_nsmul]
      exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _
        (Submodule.subset_span ⟨_, hm _ (w757262 i), rfl⟩))
  let G : AddSubgroup ((Fin g → ℂ) × V (Fin g)) :=
    ((φ ⟨σ, v817048 hσ⟩).toAddMonoidHom.comp (j.comp (AddMonoidHom.snd _ _))).eqLocus
      (j.comp (P.symm.toLinearEquiv.toLinearMap.toAddMonoidHom.comp (AddMonoidHom.fst _ _)))
  have w544947 {z a} : (z, a) ∈ G ↔ φ ⟨σ, v817048 hσ⟩ (j a) = j (P.symm z) := Iff.rfl
  have cg : w217210 Ω σ Λ j.ker G := ⟨h.sg, lt, h.ker,
    fun z => (w666731 h hσ (P.symm z)).2.imp fun _ k => k.2,
    fun a => (w666731 h hσ a).1.elim fun a' k => ⟨P a', w544947.2 (by rw [P.symm_apply_apply, k.2])⟩,
    fun z => by
      rw [w544947, map_zero, map_zero]
      exact ⟨fun k => ⟨_, k.symm, P.apply_symm_apply z⟩, by
        rintro ⟨l, hl, rfl⟩
        exact (hl.symm.trans (congrArg j (P.symm_apply_apply l).symm))⟩,
    fun a => by rw [w544947, map_zero, map_zero, map_eq_zero_iff _ (inj _)]; rfl,
    fun x => (h.w499379 ⟨σ, v817048 hσ⟩ x).imp fun q k => k.mono fun z k => ⟨k.1, fun a c =>
      k.2 a _ c (hP ▸ P.apply_symm_apply z)⟩⟩
  obtain ⟨H, ϑ, w589363, -, w105579, w358612⟩ := cg.w098123
  let A : LinearMap.BilinForm ℝ (V (Fin g)) := LinearMap.mk₂ ℝ (fun a b => (v229546 H (P a) (P b)).im)
    (fun _ _ _ => by simp [v229546, mulVec_add]) (fun _ _ _ => by simp [v229546, mulVec_smul])
    (fun _ _ _ => by simp [v229546]) fun _ _ _ => by simp [v229546]
  have t0 : ϑ ≠ 0 := fun z => by
    obtain ⟨c, hc⟩ := w105579 0 0 G.zero_mem
    exact (w993465 h.sg).ne 0 (funext fun b => by simpa [z] using congrFun hc b)
  have int : w672824.Int j A := fun a ha b hb => (w292459.v585129 w589363 lt t0).2.1 _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
  refine ⟨H, A, (w292459.v585129 w589363 lt t0).1, fun a b => hP ▸ rfl, int, w017650 hσ int fun n n0 => ?_⟩
  obtain ⟨U, d, hU⟩ := w358612 n n0
  have p (x) : P ((P.symm.toLinearEquiv.toLinearMap ∘ₗ U) x) = U x := P.apply_symm_apply _
  exact ⟨P.symm.toLinearEquiv.toLinearMap ∘ₗ U, fun a ha => ⟨⟨v817048 hσ, (hU a ha).1⟩, fun b hb =>
    ((hU a ha).2.2 b hb).trans (by rw [← p a, ← p b]; rfl)⟩⟩

def w303205 {A : w589644 K} (j : V (Fin g) →+ w632472 A e) (γ : v419327 K) (σ : RingAut ℂ)
    (B : V (Fin g) → V (Fin g) → ℝ) : Prop :=
  ∀ (n : ℕ) (P Q : v790910.w207321 A) a b a' b', n ≠ 0 → n • P = 0 → n • Q = 0 → v790910.w300491.map A e rfl P = j a →
    v790910.w300491.map A e rfl Q = j b → v790910.w300491.map A e rfl (γ • P) = j a' → v790910.w300491.map A e rfl (γ • Q) = j b' →
      σ (ex (16 * sym a b) ^ (2 * n)) = ex (B a' b') ^ (2 * n)

open CategoryTheory in
theorem w658666 [NumberField K] {A : w589644 K} {j : V (Fin g) →+ w632472 A e} (t : w062698 A Ω j) (γ : v419327 K) :
    ∃ σ : RingAut ℂ, (∀ z, σ (e z) = e (γ.1 z)) ∧
      (∃ (H : Matrix (Fin g) (Fin g) ℂ) (B : LinearMap.BilinForm ℝ (V (Fin g))), H.PosSemidef ∧
        (∀ a b, B a b = (v229546 H (w443008 Ω a) (w443008 Ω b)).im) ∧ w672824.Int j B ∧ w303205 j γ σ fun a b => B a b) ∧
      ((∀ P : v790910.w207321 A, 8 • P = 0 → γ • P = P) → σ Complex.I = Complex.I →
        w303205 j γ σ fun a b => 16 * sym a b) := by
  obtain ⟨k₁, m, m0, k₂⟩ := t.ker
  let io := v790910.w300491.map A (i := algebraMap K w340002) e rfl
  have inj : Function.Injective io := v790910.w350878 A e rfl
  have alg {n : ℕ} (z : n ≠ 0) {y : w632472 A e} (q : n • y = 0) : ∃ P, io P = y :=
    v790910.w996960 (v790910.w491231 v490912) rfl z q
  have fx (σ : w217432.v050344 (e '' K)) : ∀ z ∈ K, σ.1 (e z) = e z := fun z k => σ.2 _ ⟨z, k, rfl⟩
  let φ : w217432.v050344 (e '' K) →* Module.End ℤ (w632472 A e) :=
    { toFun σ := (w391106 A (fx σ)).toIntLinearMap
      map_one' := LinearMap.ext fun P => v790910.w300491.ext (by
        change v790910.w756521 (RingHom.id ℂ) ≫ P.v207258 = _
        simp [v790910.w756521])
      map_mul' σ τ := LinearMap.ext fun P => v790910.w300491.ext (by
        change v790910.w756521 ((σ.1 : ℂ →+* ℂ).comp (τ.1 : ℂ →+* ℂ)) ≫ P.v207258 =
          v790910.w756521 (σ.1 : ℂ →+* ℂ) ≫ v790910.w756521 (τ.1 : ℂ →+* ℂ) ≫ P.v207258
        simp [v790910.w756521]) }
  have w733344 (σ : w217432.v050344 (e '' K)) (ν : v419327 K) (q : ∀ z, σ.1 (e z) = e (ν.1 z)) (P) :
      φ σ (io P) = io (ν • P) := v790910.w300491.ext (by
    change v790910.w756521 (σ.1 : ℂ →+* ℂ) ≫ v790910.w756521 e ≫ _ =
      v790910.w756521 e ≫ v790910.w756521 (ν.1 : w340002 →+* w340002) ≫ _
    rw [← Category.assoc, ← Category.assoc, v790910.v739701.w463656, v790910.v739701.w463656]
    congr 2
    exact RingHom.ext q)
  have ga : J.w950745 Ω j φ := ⟨t.sg, ⟨k₁, m, m0, k₂⟩,
    fun σ a => t.w069986 _, fun n y z q => by
      obtain ⟨P, rfl⟩ := alg z q
      obtain ⟨S, hS⟩ := v790910.w253155 P
      refine ⟨S, fun σ k => ?_⟩
      obtain ⟨ν, hν⟩ := w488465 e (fx σ)
      rw [w733344 σ ν hν, hS ν fun z w => e.injective ((hν z).symm.trans (k z w))],
    fun σ => t.v650697 (fx σ)⟩
  obtain ⟨σ, hσ⟩ := w944604 e γ.1
  have w357546 : ∀ z ∈ K, σ (e z) = e z := fun z hz => by rw [hσ, γ.2 z hz]
  have key {B} (h : w682678 j φ B σ) : w303205 j γ σ fun a b => B a b :=
    fun n P Q a b a' b' n0 hP hQ ha hb ha' hb' => h n a b a' b' n0
      (by rw [map_nsmul, ← ha, ← map_nsmul, hP, map_zero]) (by rw [map_nsmul, ← hb, ← map_nsmul, hQ, map_zero])
      ⟨w672824.v817048 w357546, by rw [← ha, ← ha']; exact w733344 _ γ hσ P⟩ ⟨w672824.v817048 w357546, by rw [← hb, ← hb']; exact w733344 _ γ hσ Q⟩
  obtain ⟨H, B, h₁, h₂, h₃, h₄⟩ := w685774 ga w357546
  refine ⟨σ, hσ, ⟨H, B, h₁, h₂, h₃, key h₄⟩, fun f i => key (w880104 ga ⟨σ, w672824.v817048 w357546⟩ (fun a ha => ?_) i)⟩
  rw [map_nsmul] at ha
  obtain ⟨P, hP⟩ := alg (by decide) ha
  rw [← hP, w733344 _ γ hσ, f P (inj (by rw [map_nsmul, hP, ha, map_zero]))]

end w595962
