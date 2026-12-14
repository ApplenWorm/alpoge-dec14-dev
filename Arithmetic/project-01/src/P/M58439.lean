import P.M45289
import P.M71501

noncomputable section

open MvPolynomial IntermediateField w341306 w341306.w618655
open Filter hiding map

namespace w675311.E

namespace w261240
open w341306.w618655.w182288

theorem v105279 (o : v119115) (gi : w563437) (w648733 : w783066) (D : w704127) (h : ∀ e, v090508 D.n D.d D.a D.b e D.G)
    (c : w837877 (w536605 D.y) (D.N - (D.n + 1)) D.e (w258717 D.G)) :
    ∃ (K : Type) (_ : Field K) (_ : CharZero K) (_ : Algebra K ℂ) (z : Fin D.T → K) (F : w572068 D.s D.N K),
      D.y = algebraMap K ℂ ∘ z ∧ adjoin ℚ (Set.range z) = ⊤ ∧ w258717 D.G = map (algebraMap K ℂ) F ∧ w371974 D.n D.d D.a D.b F ∧
        ∀ O : ValuationSubring K, Set.range z ⊆ O → v379426 (D.N - (D.n + 1)) D.d O F := by
  obtain ⟨K, _, _, _, z, e, top⟩ := w341306.w618655.w182288.gen D.y
  have sub : ∀ O : ValuationSubring K, Set.range z ⊆ O → w536605 D.y ⊆ algebraMap K ℂ '' O := fun O l => by
    rintro _ (rfl | ⟨i, rfl⟩)
    exacts [⟨0, O.zero_mem, map_zero _⟩, ⟨z i, l ⟨i, rfl⟩, (congrFun e i).symm⟩]
  obtain ⟨F, hF⟩ := (mem_range_map_iff_coeffs_subset (f := algebraMap K ℂ) (x := w258717 D.G)).2 fun a m => by
    obtain ⟨α, -, rfl⟩ := mem_coeffs_iff.1 m
    exact Set.image_subset_range _ _ (sub ⊤ (fun _ _ => ValuationSubring.mem_top _) (c.1 α))
  have g := (gi _ _ _ _ _ _ D.G (h 0).2.1).2 h
  rw [← hF] at g c
  replace g := ((o.w149801 _ _ _ _ _ _ K F).2 ℂ _).1 g
  exact ⟨K, _, ‹_›, _, z, F, e, top, hF.symm, g, fun O l =>
    ⟨F, 1, (w648733 _ _ _ _ _ K ℂ _ F g.w248965).2 O _ (sub O l) c, (o.w547636 _ _ _ _).1.symm⟩⟩

theorem w727026 (o : v119115) (sz : v686540) {s N p : ℕ} {K ι : Type} [Field K] [CharZero K] [Algebra K ℂ] [Fintype ι] {z : ι → K}
    (top : adjoin ℚ (Set.range z) = ⊤) {F : w572068 s N K} {τ : Fin p → K} {g : GL (Fin N) (AlgebraicClosure K)}
    {_ : Algebra ℚ (AlgebraicClosure K)} (ga : ∀ α, IsAlgebraic (adjoin ℚ (Set.range fun a => algebraMap K (AlgebraicClosure K) (τ a)))
      ((w547636 g.val (map (algebraMap K (AlgebraicClosure K)) F)).coeff α)) :
    ∀ᶠ b in atTop, w492574 b (map (algebraMap K ℂ) F) (algebraMap K ℂ ∘ z) (algebraMap K ℂ ∘ τ) := by
  obtain ⟨ψ, hψ⟩ : ∃ ψ : AlgebraicClosure K →+* ℂ, ψ.comp (algebraMap K _) = algebraMap K ℂ :=
    ⟨_, (IsAlgClosed.lift : AlgebraicClosure K →ₐ[K] ℂ).comp_algebraMap⟩
  have e : w547636 (g.val.map ψ) (map (algebraMap K ℂ) F) = map ψ (w547636 g.val (map (algebraMap K _) F)) := by
    rw [((o.w547636 _ _ _ _).2.2.2.2.2.1 ℂ ψ).1, MvPolynomial.map_map, hψ]
  have a1 := eventually_all.2 fun i => eventually_all.2 fun j => ((sz _ ℂ (algebraMap K ℂ ∘ z) _).2 (v784864 (K := K) ψ
    (fun a => (RingHom.congr_fun hψ a).symm ▸ v509008 (algebraMap K ℂ) (top.ge trivial)) (Algebra.IsAlgebraic.isAlgebraic (g.val i j)))).1
  have a2 := (eventually_all_finite (fin _)).2 (Set.forall_mem_range
    (p := fun c => ∀ᶠ b in atTop, w851393 b (algebraMap K ℂ ∘ τ) (ψ c)).2 fun α =>
      ((sz _ ℂ (algebraMap K ℂ ∘ τ) _).2 (v784864 ψ (fun a => hψ ▸ v509008 ψ a.2) (ga α))).1)
  filter_upwards [a1, a2] with b u v
  exact ⟨g.val.map ψ, g⁻¹.val.map ψ, by rw [← Matrix.map_mul, Units.mul_inv, Matrix.map_one _ (map_zero ψ) (map_one ψ)], u,
    fun α => by rw [e, coeff_map]; exact v _ ⟨α, rfl⟩⟩

end w261240

theorem w218605 : v119115 → w990209 → w563437 → w783066 → w210419 → v875870 w093909 := by
  intro o e gi w648733 ⟨hm, cl, fib, w249014⟩ D
  by_cases h : ∀ e, v090508 D.n D.d D.a D.b e D.G
  swap
  · obtain ⟨k, hk⟩ := not_forall.1 h
    exact ⟨k, fun _ _ g => (hk (g k le_rfl)).elim⟩
  by_cases c : (0 < D.a ∧ D.b = 0) ∧ w837877 (w536605 D.y) (D.N - (D.n + 1)) D.e (w258717 D.G)
  swap
  · exact ⟨0, fun _ a _ b => (c ⟨a, b⟩).elim⟩
  obtain ⟨K, _, _, _, z, F, w445233, top, w772004, w281695, mod⟩ := w261240.v105279 o gi w648733 D h c.2
  rw [c.1.2] at w281695
  obtain ⟨c', θ, w470490, tor⟩ := hm D.a c.1.1 D.N D.n D.d (v167553 D.s D.N D.d)
  obtain ⟨𝒞, hC⟩ := cl _ _ _ _ _ _ θ tor
  obtain ⟨p, m, τ, f, g, w465623, w085608, ga, fr⟩ := fib _ _ _ _ _ _ c' θ 𝒞 w470490 ℚ K F {Set.range z} ((hC K F).2 w281695) (Set.finite_singleton _)
    fun T q O _ l => mod O (Set.mem_singleton_iff.1 q ▸ l)
  obtain ⟨k, l, u, v⟩ := ((eventually_ge_atTop p).and ((w249014 _ K p m z τ f top w465623 w085608 fun O q => by
    simpa only [Set.mem_singleton_iff, exists_eq_left, Set.range_subset_iff, SetLike.mem_coe] using fr O q).and
      (w261240.w727026 o e.sized top ga))).exists
  refine ⟨k, fun E _ _ _ => ⟨p, l, algebraMap K ℂ ∘ τ, ?_⟩⟩
  rw [w445233, w772004]
  exact ⟨((e.transfer _ K ℂ _ E k p z).2 _).2 ⟨τ, rfl, u E⟩, v⟩

end w675311.E
