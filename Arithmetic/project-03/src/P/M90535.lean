import P.M17634
import P.M95388
import P.M70347
import P.M00543
import P.M57298

noncomputable section
namespace w439130.w611278.w732448
open CategoryTheory AlgebraicGeometry Limits CartesianMonoidalCategory NumberField w681870 w439130.w611278.Dual w561494 v651840

theorem w315792 : w220530 := by
  intro K _ W _
  obtain ⟨A, c, θ, dim, hc, hθ⟩ := w361302 K W
  refine ⟨⟨A.X, A.grp, A.proper, A.integral⟩, fun P x => c.w588642 P x, θ, dim, hθ, fun F _ P => ⟨c.w360555 P, fun x h =>
    ⟨h.imp fun _ h => h.2.1, fun _ => h.smul c, fun σ => h.map c σ, fun E _ e i w => ⟨?_, fun v w573381 => ?_⟩⟩⟩⟩
  · exact (hc F _ x (h.imp fun _ h => h.2.1)).1 ⟨Additive.ofMul (Over.homMk P w), h⟩
  · subst w573381
    obtain ⟨Q, -, hQ⟩ := w123946.v209447.w588642.v478784 c e i (P := Over.homMk P w) h
    exact ⟨_, hQ⟩

theorem w993968 : v595967 := fun K => ⟨⟨w053553 K, w492558.w339363, inferInstanceAs (IsIso (𝟙 _))⟩,
  fun A B => ⟨w492558.v227210 A B, fst _ _, snd _ _, w492558.w063600 A B,
    by rw [lift_fst_snd]; infer_instance, inferInstance, inferInstance⟩⟩

theorem w496326 : w772239 := fun _ A _ _ _ _ ⟨φ⟩ =>
  w595962.w121221 (A := ⟨A.toOver, A.grp, A.proper, A.integral⟩) φ

theorem w745833 (g : ℕ) : ∃ (K : IntermediateField ℚ (AlgebraicClosure ℚ)) (_ : NumberField K)
    (A : w864268 K) (𝒩 : w611878 A (𝓞 K)), A.dim = g ∧ 𝒩.w119823 ∧ IsProper 𝒩.hom := by
  open w503450 in
  have hΔ : IsUnit w819115.Δ := by rw [w411889]; exact isUnit_one
  open w503450 in
  obtain ⟨E, c, -, dim, hc, -⟩ := w361302 w684520 w272781
  obtain ⟨M, j, w942729, -, pb, -⟩ := w952861 _ _ E c hΔ
    (by rw [← WeierstrassCurve.Projective.map_polynomial]; exact hc)
  have := M.proper
  obtain ⟨A, 𝒩, d, h, p⟩ : ∃ (A : w864268 w503450.w684520)
      (𝒩 : w611878 A (𝓞 w503450.w684520)), A.dim = g ∧ w024565 𝒩.hom ∧ IsProper 𝒩.hom := by
    induction g with
    | zero => exact ⟨_, w354542 _ _, w492558.w339363, w968408, inferInstanceAs (IsProper (𝟙 _))⟩
    | succ n ih =>
      obtain ⟨A, 𝒩, d, h, p⟩ := ih
      have := 𝒩.smooth
      have s := (IsPullback.of_hasPullback A.toOver.hom E.X.hom).flip.paste_horiz pb
      rw [← 𝒩.isPullback.w] at s
      have top : IsPullback (pullback.lift _ _ ((Category.assoc _ _ _).trans s.w.symm)) (pullback.fst _ _)
          (pullback.fst 𝒩.hom M.space.hom) 𝒩.w630204 := IsPullback.of_right (by rwa [pullback.lift_snd])
        (pullback.lift_fst _ _ _) (IsPullback.of_hasPullback 𝒩.hom M.space.hom).flip
      have p' : IsProper (pullback.fst 𝒩.hom M.space.hom ≫ 𝒩.hom) := inferInstance
      exact ⟨w492558.v227210 A ⟨E.X, E.grp, E.proper, E.integral⟩, ⟨_, pullback.fst 𝒩.hom M.space.hom ≫ 𝒩.hom,
        inferInstance, inferInstance, inferInstance, _, top.paste_vert 𝒩.isPullback⟩,
        (w492558.w063600 _ _).trans (congrArg₂ (· + ·) d dim),
        h.v227210 (w605757 (a := w503450.w871079) hΔ M), p'⟩
  exact ⟨_, inferInstance, A, 𝒩, d, h.w134558 (.id_horiz _) 𝒩.isPullback.w, p⟩

theorem w150724 (law : w314513) (red : w713608) : w710469 := fun g =>
  let ⟨K, _, A, 𝒩, d, n, p⟩ := w745833 g
  let ⟨l, h, _⟩ := law K _ A 𝒩 n
  ⟨K, inferInstance, A, 𝒩, d, n, (red K A 𝒩 l p h).2⟩

end w439130.w611278.w732448
