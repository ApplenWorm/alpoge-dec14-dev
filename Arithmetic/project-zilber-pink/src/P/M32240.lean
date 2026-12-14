import P.M29731
import P.M72776
import P.M65054
import P.M71773
set_option autoImplicit false
noncomputable section
namespace w581521.w556393
open w380013 MvPowerSeries v297605
open Ideal (span)

section
variable {p m : ℕ} {R S A : Type} [CommRing R] [CommRing S] [CommRing A]
theorem v297605.w384715 (el : w760503) (hp : p.Prime) (hS : w590302 p S) {η : R →+* S} (h : w377851 p η) : w925012 p η := fun B _ => el p R S B η hp hS h

theorem v297605.v387518 {P : Ideal A} (c : IsAdicComplete P A) : IsAdicComplete (P.comap (constantCoeff (σ := Fin m))) (w413510 m A) := by
  have : P.comap (constantCoeff (σ := Fin m)) = P.map C ⊔ w442963.w165267 (Fin m) A := le_antisymm (fun f hf => by
    obtain ⟨g, e, -⟩ := w442963.v989340 f
    rw [e]
    exact add_mem (Ideal.mem_sup_left (Ideal.mem_map_of_mem _ hf)) (Ideal.mem_sup_right (sum_mem fun i _ =>
      Ideal.mul_mem_right _ _ (w442963.w598701 i)))) (sup_le (Ideal.map_le_iff_le_comap.2 fun a h => by simpa using h)
      (Ideal.span_le.2 (by rintro _ ⟨i, rfl⟩; simp)))
  rw [this]
  exact w442963.w469408 c

theorem v297605.w896011 {U V : w798693 p A m} {π : U.S →+* V.S} (h : w954675 U V π) : w377851 p π := by
  obtain ⟨f, f1, f2⟩ := U.w368920
  obtain ⟨g, g1, g2⟩ := V.w368920
  refine ⟨Ideal.quotientMap _ π (w412706 π), w506710 f1 ?_, rfl⟩
  convert g1
  refine Ideal.Quotient.ringHom_ext ?_
  rw [RingHom.comp_assoc, f2, g2]
  exact MvPolynomial.ringHom_ext (fun w => by simp [show π (U.j w) = V.j w from DFunLike.congr_fun h.1 w]) fun i => by simp [h.2]

theorem w371044.w323419 (h : w371044 p A) (w : A) : ∃ a b, w = a ^ p + p * b := by
  have := Ideal.Quotient.nontrivial_iff.2 h.2.2.1.ne_top
  have := (Ideal.Quotient.mk (w584435 p A)).domain_nontrivial
  obtain ⟨a, b, e⟩ := h.2.2.2 _ (Polynomial.monic_X_pow_sub_C w h.1.ne_zero) (by
    rw [Polynomial.degree_X_pow_sub_C h.1.pos]; exact Nat.cast_pos.2 h.1.pos)
  refine ⟨a, -b, ?_⟩
  simp only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C] at e
  linear_combination -e
end

theorem w327868 (el : w760503) (e1 : w842124) : w914625 := fun p W _ m U hW z hz => by
  have L := w384715 el hW.1 U.pad U.w368920
  refine ⟨?_, fun θ hθ r h hr => ?_⟩
  · have := w933271 L hW.2.1.2 (Ideal.mem_span_singleton_self _) (v297605.v387518 hW.2.1.2) z
    rwa [show z.comp U.j = RingHom.id W from hz] at this
  have := (e1 p W m U hW).1
  obtain ⟨s, a, b⟩ := v807956 L hz hθ.1 hθ.2.1 hθ.2.2 (fun f => (w442963.v989340 f).imp fun _ => And.left) (fun B _ I c => w442963.w380268 c)
    (span {(p : U.S), h}) (Ideal.subset_span (.inl rfl)) r (by rwa [Ideal.map_span, Set.image_pair, map_natCast])
  exact ⟨s, a ▸ isUnit_one, b⟩

theorem w857468 (el : w760503) : w258687 := fun p W _ m U hW => by
  have L := w384715 el hW.1 U.pad U.w368920
  obtain ⟨θ, ⟨h1, h2, h3⟩, -⟩ := w933271 L U.pad.2 (Ideal.mem_span_singleton_self _) (v297605.v387518 U.pad.2) (RingHom.id _)
  obtain ⟨d, hd⟩ := w175443 θ h1 h2 h3
  refine ⟨fun V π => w896011, d, hd, fun T _ u δ c => v113546 L hd c (D := δ.toLinearMap.toAddMonoidHom.comp u.toAddMonoidHom)
    (fun a b => (congrArg δ (u.map_mul a b)).trans (δ.leibniz _ _)) (w323419 hW.w323419 c (u := u.comp U.j) δ), fun τ hτ =>
    ⟨_, w420786 _ MvPolynomial.C hW.2.2.1 ?_ ?_ fun B _ I => v511422 L hd hτ I, rfl⟩⟩
  · exact RingHom.finiteType_algebraMap.2 inferInstance
  obtain ⟨f, f1, f2⟩ := U.w368920
  have : ((f.comp (Ideal.Quotient.mk _)).comp MvPolynomial.C).FiniteType :=
    ((RingHom.FiniteType.of_finitePresentation f1.2).comp (.of_surjective _ Ideal.Quotient.mk_surjective)).comp
      (RingHom.finiteType_algebraMap.2 inferInstance)
  convert this using 1
  rw [f2]
  ext w
  simp

theorem w430807 (el : w760503) (e1 : w842124) : w703814 := fun p W _ m U hW => by
  have ms : ∀ {A : Type} [CommRing A] {a : A}, a ∈ w584435 p A ↔ (p : A) ∣ a := Ideal.mem_span_singleton
  refine ⟨fun 𝒪 h i => ?_, fun V π hπ => ?_⟩
  · induction i with
    | zero => simp
    | succ i ih =>
      intro f hf
      obtain ⟨f, rfl⟩ := h f fun z a b => (dvd_pow_self _ i.succ_ne_zero).trans (hf z a b)
      rw [pow_succ']
      refine mul_dvd_mul_left _ (ih f fun z a b => ?_)
      obtain ⟨c, e⟩ := hf z a b
      rw [map_mul, map_natCast, pow_succ', mul_assoc] at e
      exact ⟨c, hW.2.1.1.1 e⟩
  have L := w384715 el hW.1 V.pad (w896011 hπ)
  obtain ⟨f, hf, e⟩ := w896011 hπ
  have sc : ∀ z : V.S →+* W, z.comp π ∈ U.w380327 ↔ z ∈ V.w380327 := fun z => by
    show (z.comp π).comp U.j = _ ↔ z.comp V.j = _
    rw [RingHom.comp_assoc, hπ.1]
  have key : ∀ b, ¬ (p : V.S) ∣ b → ∃ a, ¬ (p : U.S) ∣ a ∧ ∀ z ∈ U.w380327, ¬ (p : W) ∣ z a →
      ∃ z' : V.S →+* W, z'.comp π = z ∧ ¬ (p : W) ∣ z' b := fun b hb => by
    obtain ⟨a, a1, a2⟩ := w325576 hf e (b := b) fun h => hb (ms.1 ((e1 p W m V hW).2.1 h))
    refine ⟨a, mt ms.2 a1, fun z hz h => ?_⟩
    have w481483 : ∀ w, z (U.j w) = w := DFunLike.congr_fun hz
    have := hW.2.2.1
    obtain ⟨Q, w087246, w105579, w358612⟩ := a2 _ (Ideal.comap_isMaximal_of_surjective z (K := w584435 p W) fun w => ⟨_, w481483 w⟩) (w412706 z) (mt ms.1 h)
    obtain ⟨y, hy, rfl⟩ := (e1 p W m V hW).2.2.1 Q w087246
    obtain ⟨y', w223984, y2⟩ := L.w758238 hW.2.1.2 (Ideal.mem_span_singleton_self _) z y fun r => by
      have : y (π (r - U.j (z r))) ∈ w584435 p W := w358612.ge (Ideal.mem_comap.2 (by rw [map_sub, w481483, sub_self]; exact zero_mem _))
      rwa [map_sub, map_sub, show y (π (U.j (z r))) = z r from DFunLike.congr_fun ((sc y).2 hy) (z r)] at this
    exact ⟨y', y2, fun h => w105579 (Ideal.mem_comap.2 (by simpa using sub_mem (ms.2 h) (w223984 b)))⟩
  have G : ∀ (P : Ideal U.S) (Q : Ideal V.S), P.IsPrime → Q.IsPrime → (p : U.S) ∈ P → P ≤ Q.comap π →
      ∃ Q' ≤ Q, Q'.IsPrime ∧ w584435 p V.S ≤ Q' ∧ Q'.comap π = P := fun P Q hP hQ l h => w113447 hf e hP hQ
    ((Ideal.span_singleton_le_iff_mem _).2 l) ((Ideal.span_singleton_le_iff_mem _).2 (map_natCast π p ▸ Ideal.mem_comap.1 (h l))) h
  refine ⟨fun 𝒪 h b hb => by_contra fun c => ?_, fun 𝒪 hV h b hb => ?_, fun hU hV => ?_, fun P Q hP hQ l h =>
    (G P Q hP hQ l h).imp fun _ k => ⟨k.1, k.2.1, k.2.2.2⟩⟩
  · obtain ⟨a, a1, a2⟩ := key b c
    refine a1 (h a fun z w617143 w020316 => by_contra fun k => ?_)
    obtain ⟨y, rfl, y2⟩ := a2 z w617143 k
    exact y2 (hb y ((sc y).1 w617143) w020316)
  · refine ms.1 (v297605.v202846 hf e hV (K := span {(p : V.S), b}) (Ideal.span_mono (Set.singleton_subset_iff.2 (.inl rfl)))
      (fun a ha => ms.2 (h a ?_)) (Ideal.subset_span (.inr rfl)))
    rintro _ w617143 ⟨z, w020316, rfl⟩
    obtain ⟨u, v, k⟩ := Ideal.mem_span_pair.1 (Ideal.mem_comap.1 ha)
    show _ ∣ z (π a)
    rw [← k, map_add, map_mul, map_mul, map_natCast]
    exact dvd_add (dvd_mul_left _ _) ((hb z ((sc z).1 w617143) w020316).mul_left _)
  have n1 : ¬ (p : V.S) ∣ 1 := fun h => one_ne_zero (v750018 V.pad.2.toIsHausdorff fun n => one_pow (M := V.S) n ▸ pow_dvd_pow_of_dvd h n)
  obtain ⟨a, a1, a2⟩ := key 1 n1
  refine ⟨fun x hx => ?_, a, a1, fun z hz h => (a2 z hz fun k => hW.2.2.1.ne_top (Ideal.eq_top_of_isUnit_mem _ (ms.2 k) h)).imp
    fun _ => And.left⟩
  obtain ⟨M, m1, w066881⟩ := Ideal.exists_le_maximal (w584435 p V.S) ((Ideal.ne_top_iff_one _).2 (mt ms.1 n1))
  obtain ⟨Q, -, -, w087246, w105579⟩ := G _ M hU m1.isPrime (Ideal.mem_span_singleton_self _) ((w412706 π).trans (Ideal.comap_mono w066881))
  exact ms.1 (w105579.le (w087246 (ms.2 hx)))
end w581521.w556393
