import P.M45289
import P.M77585
set_option autoImplicit false

open MvPolynomial w341306 w341306.w618655
open Filter hiding map
namespace w675311.E
open w933254

theorem w933254.v044035 (o : v119115) (wd : w903617) (w249014 : w271690) {s N n d a b T : ℕ} (y : Fin T → ℂ) (G : Fin (s + 1) → v288669 N (Subfield.closure (Set.range y)))
    (hG : ∀ j, (G j).IsHomogeneous d) (hn : n + 1 ≤ N) (g : w371974 n d a b (w258717 G)) : ∃ k, w466844 n a b k (w910061 (algebraMap _ ℂ) G) y := by
  have w807418 := fun T f => den y (T := T) f
  generalize Subfield.closure (Set.range y) = K at G hG g w807418
  obtain ⟨-, -, w042049, w182631, -⟩ := o.w258717 s N d K G hG
  obtain ⟨α, hα⟩ := ne_zero_iff.1 g.ne
  have ge : gen G = gen (w553143 d (w258717 G)) := le_antisymm
    (Ideal.span_le.2 (Set.range_subset_iff.2 fun j => Submodule.span_subset_span K _ _ ((Submodule.smul_mem_iff _ hα).1 (w182631 α j))))
    (Ideal.span_le.2 (Set.range_subset_iff.2 fun β => Submodule.span_subset_span K _ _ (w042049 β)))
  obtain ⟨⟨-, w942729, w032096⟩, sp, -⟩ := g.nice
  rw [← ge] at w032096 sp
  obtain ⟨T₁, e', γ, f₁, h₁⟩ := w249014 N n d a b K _ G hn ⟨hG, (o.smooth N _ K _ _ _ G 1 (ge.trans (o.move N K _ 1).1.symm)).2 w942729, w032096⟩
  obtain ⟨P, P', pp, on⟩ := v072991 (S := {x | w662836 (gen G) (algebraMap K (AlgebraicClosure K)) x}) (sp _ _)
  obtain ⟨ψ⟩ : Nonempty (AlgebraicClosure K →ₐ[K] ℂ) := ⟨IsAlgClosed.lift⟩
  choose S w427920 hS using fun t : AlgebraicClosure K => v454453 ((Algebra.IsIntegral.isIntegral (R := K) t).map ψ)
  have fin : (T₁ ∪ ⋃ u : Fin N × Fin N, S (P u.1 u.2) ∪ S (P' u.1 u.2)).Finite := f₁.union (Set.finite_iUnion fun u => (w427920 _).union (w427920 _))
  obtain ⟨U, u0, hU⟩ := w807418 _ fin
  obtain ⟨k, ⟨⟨w456038, w475049⟩, w303567, w824431⟩, w353047⟩ := (((h₁.and (eventually_ge_atTop e')).and ((wd _ U 0).2.1.and ((eventually_all_finite fin).2 fun t m =>
    (hU t m).elim fun Q q => (wd _ Q 0).2.1.mono fun k w => (⟨Q, w, q⟩ : w618655.Val k y (aeval y U * t))))).and
      (eventually_all.2 fun u : Fin N × Fin N => (hS (P u.1 u.2)).and (hS (P' u.1 u.2)))).exists
  refine ⟨k, _, u0, ⟨U, w303567, rfl⟩, ⟨e', w475049, _, w456038 ℂ _ _ (Set.image_subset_iff.2 fun t m => w824431 t (.inl m))⟩, P.map ψ, P'.map ψ,
    by rw [← Matrix.map_mul, pp, Matrix.map_one _ (map_zero ψ) (map_one ψ)], fun i => ⟨fun j => ?_, fun j => ⟨?_, ?_⟩⟩⟩
  · exact (eval_map _ _ _).trans ((comp_aeval_apply (P i) ψ (G j)).symm.trans ((congrArg ψ ((on i).2 _ (Ideal.subset_span ⟨j, rfl⟩))).trans (map_zero ψ)))
  · exact (w353047 (i, j)).1.imp fun c h => ⟨fun l => (h.1 l).elim fun t m => m.2 ▸ w824431 t (.inr (Set.mem_iUnion.2 ⟨(i, j), .inl m.1⟩)), h.2⟩
  · exact (w353047 (i, j)).2.imp fun c h => ⟨fun l => (h.1 l).elim fun t m => m.2 ▸ w824431 t (.inr (Set.mem_iUnion.2 ⟨(i, j), .inr m.1⟩)), h.2⟩

theorem w933254.v105279 {N T d : ℕ} {J : Type} (y : Fin T → ℂ) (G : J → v288669 N ℂ) (im : ∀ j, w231743 (w536605 y) d (G j)) :
    ∃ G₀ : J → v288669 N (Subfield.closure (Set.range y)), w910061 (algebraMap _ ℂ) G₀ = G := by
  have : ∀ j, G j ∈ Set.range (map (algebraMap (Subfield.closure (Set.range y)) ℂ)) := fun j => mem_range_map_iff_coeffs_subset.2 fun c m => by
    obtain ⟨α, -, q⟩ := mem_coeffs_iff.1 m
    have z := (im j).2 α
    rw [← q] at z
    refine ⟨⟨c, z.elim (fun z => ?_) fun z => Subfield.subset_closure z⟩, rfl⟩
    rw [z]
    exact zero_mem _
  choose G₀ h using this
  exact ⟨G₀, _root_.funext h⟩

theorem w933254.w281695 (o : v119115) (wd : w903617) (gi : w563437) (w249014 : w271690) {s N n d a b T : ℕ} (y : Fin T → ℂ) (G : Fin (s + 1) → v288669 N ℂ)
    (ap : ∀ e, v090508 n d a b e G) (im : ∀ j, w231743 (w536605 y) d (G j)) : ∃ k, w466844 n a b k G y := by
  obtain ⟨⟨-, hn⟩, ho, -⟩ := ap 0
  have g := (gi s N n d a b G ho).2 ap
  obtain ⟨G₀, e⟩ := v105279 y G im
  have hG : ∀ j, (G₀ j).IsHomogeneous d := fun j => IsHomogeneous.of_map (algebraMap _ ℂ).injective (by
    have := ho j
    rw [← e] at this
    exact this)
  have p := (o.w258717 s N d _ G₀ hG).2.2.2.2.2.2.1 ℂ (algebraMap _ ℂ)
  rw [e] at p
  rw [← p] at g
  rw [← e]
  exact v044035 o wd w249014 y G₀ hG hn (((o.w149801 s N n d a b _ (w258717 G₀)).2 ℂ _).1 g)

theorem w088450 : v119115 → w990209 → w563437 → w271690 → v875870 w864013 := by
  intro o e gi w249014 D
  unfold w864013
  rcases Classical.em (∀ e, v090508 D.n D.d D.a D.b e D.G) with ap | ap
  · rcases Classical.em (∀ j, w231743 (w536605 D.y) D.d (D.G j)) with im | im
    · obtain ⟨k, h⟩ := w281695 o e.w200202 gi w249014 D.y D.G ap im
      exact ⟨k, fun _ _ _ => h⟩
    · exact ⟨0, fun _ _ q => absurd q im⟩
  · obtain ⟨k, h⟩ := not_forall.1 ap
    exact ⟨k, fun _ q => absurd (q k le_rfl) h⟩

end w675311.E
