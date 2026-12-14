import P.M54285

set_option autoImplicit false
noncomputable section
namespace w581521.w167885.w864864
open Matrix MvPolynomial NumberField w581521.w933418 w128585
open Subring (inclusion closure)
variable {D : w063846} {C : D.v410370} {s : v088177} {K : w559729} {W : w128585 D C s K} {y y' : w295602 D.n ℝ} {a b : W.F} {S S' T : Subring W.F}
  {O : Subring ℂ} {M M' d p l N : ℕ} {α : w427199 D.n ℚ} {i : Fin (C.r 3)} {j j' : Fin W.n} {σ : ℂ ≃+* ℂ} {u : ℕ → w427199 D.n ℤ}
  {Ψ : W.F ≃+* W.F} {V : ValuationSubring ℂ} {v : v921748 p} {H : w692049.w555103 s.N l}
variable {R Q : Type} [CommRing R] [CommRing Q] (δ : W.w704127 v M R)
theorem w731930 (r : W.v031281 v.V M δ.j (δ.S.map Ψ.toRingHom)) (fx : ∀ a ∈ W.S δ.j, Ψ a = a) {x₀ : R →+* v.V}
    (h : ∀ a : δ.S, W.w820043 y (Ψ a) (x₀ (δ.lam a))) : ∃ δ' : W.w704127 v M R, δ.w943200 δ' (.id R) ∧
      ∀ (x : R →+* v.V) y, (∀ a : δ.S, W.w820043 y (Ψ a) (x (δ.lam a))) → δ'.w588642 x y := by
  have e : (δ.lam.comp (e721402 δ.S Ψ.toRingHom).symm.toRingHom).comp (inclusion r.le) = δ.φ := RingHom.ext fun a =>
    congrArg δ.lam (Subtype.ext (Ψ.injective ((w782837 (f := Ψ.toRingHom) _).trans (fx a a.2).symm)))
  have q : ∀ (x : R →+* v.V) y, (∀ a : δ.S, W.w820043 y (Ψ a) (x (δ.lam a))) →
      W.w300491 y ((w427383 v x).comp (δ.lam.comp (e721402 δ.S Ψ.toRingHom).symm.toRingHom)) := fun x y h a => by
    rw [← w782837 a]; exact h _
  exact ⟨⟨δ.j, _, r, δ.w073250, _, δ.g, e.symm ▸ δ.w779923, e.symm ▸ δ.iso, x₀, y, q _ _ h⟩, ⟨rfl, rfl, fun a => DFunLike.congr_fun e a⟩, q⟩
theorem w986056 (μ : S →+* R) {b : S} {c : w340002} (e : b.1 = algebraMap _ _ c) : IsAlgebraic ℤ (μ b) :=
  ((isAlgebraic_algHom_iff S.subtype.toIntAlgHom S.subtype_injective).1 (e.symm ▸ ((isAlgebraic_algHom_iff (algebraMap w340002 ℂ).toIntAlgHom
    (algebraMap w340002 ℂ).injective).1 ((IsFractionRing.isAlgebraic_iff ℤ ℚ ℂ).2 (w556321 c))).algHom (algebraMap w340002 W.F).toIntAlgHom :
      IsAlgebraic ℤ b.1)).algHom μ.toIntAlgHom
theorem w631263 {n : ℕ} {t : Fin n → R} (g : w265480 p t) : ¬ (p : R) ∣ 1 := fun h =>
  ((Ideal.Quotient.isDomain_iff_prime _).1 g.2.2).ne_top (Ideal.span_singleton_eq_top.2 (isUnit_of_dvd_one h))
variable (A : W.w706838 H N)
include A
theorem w827868 {ε : S →+* ℂ} (h : W.w300491 y ε) {b : S} {c : w340002} (e : b.1 = algebraMap _ _ c) : ε b = c := (h b).v584265 (e ▸ A.w688498 h.v509008 c)
variable (P : W.w022746 N v) (w918455 : w136927)
include P w918455
theorem sig (w619158 : w942839) (x : R →+* v.V) : ∃ σ, v821721 v.V σ ∧ ∀ (b : δ.S) (c : w340002), b.1 = algebraMap _ _ c → (x (δ.lam b) : ℂ) = σ c := by
  obtain ⟨x₀, y, h⟩ := δ.pt
  obtain ⟨⟨R', _, ι, cp⟩, q⟩ := w619158 p _ R _ P.pr.1 δ.w779923
  obtain ⟨x₁, rfl⟩ := ((q R' ι cp).2.2.2.2.1 v.V x₀ P.pr.2.2.1).exists
  obtain ⟨x₂, rfl⟩ := ((q R' ι cp).2.2.2.2.1 v.V x P.pr.2.2.1).exists
  obtain ⟨σ, c, e⟩ := (w918455 p v.V _ R _ P.pr.1 v.lt P.pr.2.2.1 δ.w779923 (x₁.comp ι)).2 R' ι x₁ x₂ cp
  exact ⟨σ, c, fun b c f => (e _ (w986056 (ι.comp δ.lam) f)).trans (congrArg σ (w827868 A h f))⟩
variable (pt : v441779)
include pt
theorem up (η : R →+* Q) (g : w265480 p (η.comp δ.φ ∘ (W.P δ.j).t)) (r : Q) (n : ¬ (p : Q) ∣ r) :
    ∃ (x : Q →+* v.V) (y : _), δ.w588642 (x.comp η) y ∧ IsUnit (x r) ∧ ∀ a, IsAlgebraic ℚ (x a : ℂ) := by
  obtain ⟨x₀, y, h⟩ := δ.pt
  obtain ⟨x, a, b, c⟩ := (w918455 p v.V _ R _ P.pr.1 v.lt P.pr.2.2.1 δ.w779923 x₀).1 Q η r g n
  obtain ⟨y, e⟩ := ((pt D C s K W l H N A δ.j).2.2 _ _ _ ((w427383 v (x.comp η)).comp δ.lam) δ.w797567).1 fun b c' f =>
    (congrArg Subtype.val (c _ (w986056 δ.lam f))).trans (w827868 A h f)
  exact ⟨x, y, e, a, b⟩
omit A P in
theorem w551451 (w619158 : w942839) : w982116 := fun D C s K W l H N A p _ v P M R _ δ => by
  obtain ⟨x₀, y₀, h₀⟩ := δ.pt
  have L := δ.w797567.w955998.1
  have q := pt D C s K W l H N A δ.j
  refine ⟨⟨⟨δ.j, _, w536491 A P, ((Nat.Prime.coprime_iff_not_dvd P.pr.1).2 fun h => P.pr.2.1 (h.mul_right N)).symm, δ.φ, δ.g, δ.w779923, δ.iso,
    x₀, y₀, h₀.v163401 δ.w797567.le⟩, ⟨rfl, rfl, fun _ => rfl⟩, rfl, fun _ _ => Iff.rfl⟩, fun x => ?_, fun σ z z' u h k => ?_,
    fun Q _ η g r n => let ⟨x, y, a, b, _⟩ := up δ A P w918455 pt η g r n; ⟨x, y, a, b⟩⟩
  · obtain ⟨σ, h, e⟩ := sig δ A P w918455 w619158 x
    obtain ⟨y', u, k, c⟩ := w575726 A (w545617 A P h) h₀.v509008
    refine ⟨?_, fun y f => ⟨A.v157470 (ε := x.comp δ.φ) f, ?_⟩⟩
    · rintro rfl
      exact (q.2.2 _ _ _ _ δ.w797567).1 fun b c' f => (e b c' f).trans (((δ.w797567.w609940 σ).2 (.inr h) b b.2 _ _ _ _ k c
        (f ▸ A.w688498 h₀.v509008 c')).v584265 (f ▸ A.w688498 (C.wf _ _ _ _ k).2.1 c'))
    obtain ⟨Ψ, t⟩ := A.act σ _ _ _ (w545617 A P h) k
    have r := w475781 A P δ.w797567 h k t
    have fx : ∀ a ∈ W.S δ.j, Ψ a = a := w975370 A (w545617 A P h) t
    obtain ⟨y₁, g⟩ := (q.2.2 _ _ _ ((w427383 v x).comp (δ.lam.comp (e721402 δ.S Ψ.toRingHom).symm.toRingHom)) r).1 fun b c' f =>
      (e _ (v728589 σ.symm c') (Ψ.injective ((w782837 b).trans (f.trans (t.cs _ c' (σ.apply_symm_apply _).symm).symm)))).trans
        (σ.apply_symm_apply _)
    have g' : ∀ a : δ.S, W.w820043 y₁ (Ψ a) (x (δ.lam a)) := fun a => by
      have : W.w820043 y₁ (Ψ a) (x (δ.lam ((e721402 δ.S Ψ.toRingHom).symm (e721402 δ.S _ a)))) := g (e721402 δ.S Ψ.toRingHom a)
      rwa [RingEquiv.symm_apply_apply] at this
    obtain ⟨γ, m, rfl⟩ := ((q.2.1 _).2 y y₁ f).1 fun a => fx a a.2 ▸ g' (inclusion δ.w797567.le a)
    have g2 := fun a => (A.w355939 m f.v509008).2 (g' a)
    obtain ⟨δ', a, b⟩ := w731930 δ (Ψ := Ψ.trans (W.π (w277309 γ.1)).toRingEquiv) (by
      have := w728716 A P r m
      rwa [pS, Subring.map_map] at this) (fun a n => (congrArg (W.π _) (fx a n)).trans (A.w543339 m n)) g2
    exact ⟨δ', a, b x y g2⟩
  · obtain ⟨Ψ, t⟩ := A.act σ _ _ _ (w545617 A P h) k
    have c : ∀ (x x' : R →+* v.V) y y' w, δ.w588642 x y → (∀ r, (x' r : ℂ) = σ (x r)) → C.w180751 σ y y' w → w217210 M (w M) (u M) →
        ∀ a : δ.S, W.w820043 y' (Ψ a) (x' (δ.lam a)) := fun x x' y y' w e f k c a =>
      (f _).symm ▸ (t.lv M L a).2 (δ.w797567.w955998.2.1 a.2) _ _ _ _ k c (e a)
    obtain ⟨x, y, e, -, f⟩ := up δ A P w918455 pt (.id R) δ.w779923 1 (w631263 δ.w779923)
    obtain ⟨y', w, k', c'⟩ := w178232 k L.1 L.2 e.v509008
    obtain ⟨δ', a, b⟩ := w731930 δ (w475781 A P δ.w797567 h k t) (w975370 A (w545617 A P h) t) (c x ((σ.toRingHom.comp (w427383 v x)).codRestrict v.V
      fun r => (h _ (f r)).2 (x r).2) y y' w e (fun _ => rfl) k' c')
    exact ⟨δ', a, fun x x' y y' w e f k c' => b _ _ (c x x' y y' w e f k c')⟩
end w581521.w167885.w864864
