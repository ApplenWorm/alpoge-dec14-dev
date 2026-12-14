import P.M07041
import P.M67594

namespace w439130.v240138
open w563048.V IsLocalRing Polynomial w192637 TensorProduct
namespace w357451
variable {K L : Type} [Field K] [Field L] [Algebra K L] {W : ValuationSubring K}

variable [IsAlgClosed K] [CharZero K] [w523590 K L] {m k : ℕ} {Q : Fin m → v921748 K L} {d : Derivation K L L}
  {Δ : w194980 K L m}

omit [Algebra K L] [IsAlgClosed K] [CharZero K] [w523590 K L] in
theorem w114264 : Δ.φ false = Δ.f := rfl

omit [Algebra K L] [IsAlgClosed K] [CharZero K] [w523590 K L] in
theorem w848915 : Δ.φ true = Δ.f⁻¹ := rfl

theorem v417229 (h : w493271) {R : Subring K} (hd : d ≠ 0) (hq : ∀ q : ℚ, (q : K) ∈ R)
    (g : Δ.w767388 R Q d k) (Ω : Type) [Field Ω] [IsAlgClosed Ω] [Algebra R Ω]
    (le : ∀ b, Δ.ring R b ≤ gen R (Set.range fun x : _ × _ => Δ.e x.1 / Δ.u x.2)) :
    Nontrivial (Ω ⊗[R] Δ.ring R false) ∧
    ∀ ε : ∀ b, Ω ⊗[R] Δ.ring R b, Algebra.TensorProduct.map (AlgHom.id R Ω) (w831806 (le false)) (ε false) =
      Algebra.TensorProduct.map (AlgHom.id R Ω) (w831806 (le true)) (ε true) → ∃ ω : Ω, ∀ b, ε b = ω ⊗ₜ 1 := by
  obtain ⟨W, hR, ψ, h1, h2⟩ := (h.w952221 K).1 R Ω (algebraMap R Ω)
  have hW : ∀ q : ℚ, (q : K) ∈ W := fun q => hR (hq q)
  obtain ⟨_, c⟩ := w925507 ψ fun a => (h2 a).2
  replace c : ∀ a : R, algebraMap (ResidueField W) Ω (residue W ⟨a, hR a.2⟩) = algebraMap R Ω a :=
    fun a => (c _).trans (h1 a)
  obtain ⟨_, c'⟩ := w686007 hR
  obtain ⟨s1, s2⟩ := (h.w946033 K L).2 m Q d k Δ
  obtain ⟨s, hs, s1⟩ := s1 R g
  have eq := (h.canonical K L W hW m Q d k Δ hd (s1 _ (hs.trans hR))).1
  obtain ⟨-, ne, inv, -⟩ := h.closure K L W hW _ g.tr
  have w246440 : ∀ b, w037300 W (Δ.φ b) = w037300 W Δ.f := fun b => by
    cases b
    · rw [w114264]
    · rw [w848915, inv]
  have hV : ∀ b, ∀ V ∈ w037300 W Δ.f, ∀ x ∈ Δ.ring W.toSubring b, x ∈ V.V := fun b V hV x hx =>
    w528226 V.above ((w246440 b).ge hV).1 ((eq b).le hx)
  refine mid hR c (w037300 W Δ.f) ne (fun b => Set.range fun i => Δ.e i / Δ.u b) _ le hV (fun V v x hx =>
    (w199476 (C := V.V.toSubring)).2 ⟨fun a ha => (V.above a).2 (hR ha), by
      rintro _ ⟨⟨i, b⟩, rfl⟩; exact hV b V v _ (w551681 ⟨i, rfl⟩)⟩ hx) (fun b => ?_) fun x hx y hy e => ?_
  · obtain ⟨e, he⟩ := s2 R W.toSubring g hR c' (Set.range fun i => Δ.e i / Δ.u b) (by
      cases b
      exacts [.inl rfl, .inr (.inl rfl)])
    refine v151862 hR c _ _ (hV b) (fun x hx r => ?_) c' e he
    obtain ⟨a, ha, y, hy, e⟩ := w997823 h.1 hW (w368181 g b) ((eq b).le hx) fun V v => r V ((w246440 b).le v)
    exact ⟨a, ha, y, (eq b).ge hy, e⟩
  · have hx := (eq false).le hx
    have hy := (eq true).le hy
    rw [w114264] at hx
    rw [w848915] at hy
    exact v733743 h.1 hW g.tr hx hy e

end w357451
open w357451

theorem w143945 (h : w493271) : w997636 := by
  intro K L _ _ _ _ _ _ m Q d k Δ R hd hq g Ω _ _ le
  obtain ⟨w408590, H⟩ := v417229 h hd hq g (AlgebraicClosure Ω) le
  let ι := IsScalarTower.toAlgHom R Ω (AlgebraicClosure Ω)
  refine ⟨(Algebra.TensorProduct.map ι (AlgHom.id R (Δ.ring R false))).toRingHom.domain_nontrivial,
    fun ε hε e => ?_⟩
  have nat : ∀ b x, Algebra.TensorProduct.map (AlgHom.id R _) (w831806 (le b))
      (Algebra.TensorProduct.map ι (AlgHom.id R (Δ.ring R b)) x) = Algebra.TensorProduct.map ι (AlgHom.id R _)
        (Algebra.TensorProduct.map (AlgHom.id R Ω) (w831806 (le b)) x) := fun b x => by
    induction x with
    | tmul ω x => rfl
    | add x y hx hy => simp only [map_add, hx, hy]
  obtain ⟨ω, hω⟩ := H (fun b => Algebra.TensorProduct.map ι (AlgHom.id R _) (ε b)) (by rw [nat, nat, e])
  have : IsIdempotentElem ω := (algebraMap _ (AlgebraicClosure Ω ⊗[R] Δ.ring R false)).injective (by
    have := (hε false).map (Algebra.TensorProduct.map ι (AlgHom.id R (Δ.ring R false)))
    rw [hω] at this
    rw [map_mul]
    exact this)
  refine (IsIdempotentElem.iff_eq_zero_or_one.1 this).imp (fun e b => v748150 (Ω := AlgebraicClosure Ω) ?_)
    fun e b => v748150 (Ω := AlgebraicClosure Ω) ?_
  · rw [map_zero]; exact (hω b).trans (by rw [e, zero_tmul])
  · rw [map_one]; exact (hω b).trans (by rw [e]; rfl)

end w439130.v240138
