import P.M62199
set_option autoImplicit false

noncomputable section
open Filter Topology MeasureTheory
open scoped ContDiff
open w341306 w341306.w776185
namespace w675311.w776185
namespace w796014
variable {n : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] {G : w451715 n V} {Z : w990568 n}

theorem v426578 {f g : E n → V} {y : E n} (h : f =ᶠ[𝓝 y] g) : G.w544493 f y = G.w544493 g y := by
  simp only [w451715.w544493, w451715.w323049, w451715.w317159, w044465, v024928, h.fderiv_eq]

theorem v597811 (y : E n) : G.w544493 (fun _ => 0) y = 0 := by
  simp [w451715.w544493, w451715.w323049, w451715.w317159, w044465, v024928]

variable [FiniteDimensional ℂ V] (C : v285448) (K : v827334 G Z) {c : w289150 n Z.M} (sc : w091285 c) {A : Set (E n)} (a : A ⊆ c.target)
include C sc a

theorem v807956 (s s' : K.S) {F g : E n → V} (z : ∀ x ∉ c.source, K.ι s' x = 0) (r : ∀ y ∈ c.target, G.rep (K.ι s') c y = g y) (w586492 : ∀ y ∉ A, g y = 0)
    (hF : ∀ y ∈ A, G.rep (K.ι s) c y = F y) : K.P.Q s s' = ∫ y, G.q (F y) (g y) := by
  have e1 : ∫ x in c.source, G.q (K.ι s x) (K.ι s' x) / (Z.g x).det ∂K.μ = ∫ x, G.q (K.ι s x) (K.ι s' x) / (Z.g x).det ∂K.μ :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun x m => by rw [z x m, map_zero, zero_div]
  have e2 := ((C.w788566 n V G Z).1 _ _ ((K.range _).1 ⟨s, rfl⟩) ((K.range _).1 ⟨s', rfl⟩)).2 K.μ K.w907786 c sc _ Set.Subset.rfl c.open_source.measurableSet
  have w694113 : ∫ y in c.target, G.q (F y) (g y) = ∫ y, G.q (F y) (g y) :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun y m => by rw [w586492 y fun w => m (a w), map_zero]
  rw [c.image_source_eq_target] at e2
  refine ((C.w655658 n V G Z K).2.2.2.2.2.2.2.1 s s').trans (e1.symm.trans (e2.trans (Eq.trans (setIntegral_congr_fun c.open_target.measurableSet fun y m => ?_) w694113)))
  change G.q (G.rep (K.ι s) c y) (G.rep (K.ι s') c y) = G.q (F y) (g y)
  by_cases w : y ∈ A
  · rw [r y m, hF y w]
  · rw [r y m, w586492 y w, map_zero, map_zero]

theorem v122109 (u v : K.S) {f : E n → V} (t : v359570 A f) (e : K.ι v = G.ext c f) : K.P.Q (K.d u) v = -K.P.Q u (K.d v) := by
  have R := C.D2 n V G Z
  have w484899 := (R.2.2.1 _ ((K.range _).1 ⟨u, rfl⟩)).2 c sc
  have w830936 := (R.2.2.1 _ ((K.range _).1 ⟨v, rfl⟩)).2 c sc
  obtain ⟨-, x1, w838305⟩ := R.2.2.2 c A f sc a t
  rw [← e] at x1 w838305
  obtain ⟨A₁, k, i, l⟩ := exists_compact_between t.1 c.open_target a
  obtain ⟨A', f', t', e'⟩ := (C.w799655.2 n V A₁ c.target (G.rep (K.ι u) c) k c.open_target l fun y m => (w484899 y m).1.contDiffWithinAt).1
  rw [v807956 C K sc a (K.d u) v (F := G.w544493 f') (g := f) (fun x m => by rw [e]; exact Set.indicator_of_notMem m _) x1 t.2.2 fun y m => by
      rw [K.d_eq, (w484899 y (a m)).2]
      exact v426578 (mem_of_superset (mem_interior_iff_mem_nhds.1 (i m)) fun z w => (e' z w).symm),
    v807956 C K sc a u (K.d v) (F := f') (g := G.w544493 f) (fun x m => by rw [K.d_eq, w838305]; exact Set.indicator_of_notMem m _) (fun y m => by
      rw [K.d_eq, (w830936 y m).2]
      exact v426578 (mem_of_superset (c.open_target.mem_nhds m) x1)) (fun y m => (v426578 (mem_of_superset (t.1.isClosed.isOpen_compl.mem_nhds m) t.2.2)).trans (v597811 y))
      fun y m => (e' y (interior_subset (i m))).symm]
  exact C.w209888 n V G A' A f' f t' t

end w796014

theorem w114502 : v285448 → w287833 := by
  intro C n V _ _ _ G Z K u v
  have R := C.D2 n V G Z
  obtain ⟨m, x, A, χ, P, -⟩ := C.w799655.1 n Z (fun x => chartAt (E n) x) (fun _ => Set.univ) fun x => ⟨Z.w499379 x, mem_chart_source _ x, univ_mem⟩
  generalize (fun l => chartAt (E n) (x l)) = c at P
  have sc : ∀ l, w091285 (c l) := fun l => ((C.D1 n Z).1 _ (P.w499379 l)).1
  have t : ∀ l, v359570 (A l) fun y => χ l y ^ 2 • G.rep (K.ι v) (c l) y := fun l =>
    (C.w799655.2 n V (A l) (c l).target (G.rep (K.ι v) (c l)) (P.test l).1 (c l).open_target (P.sub l) fun y w =>
      ((R.2.2.1 _ ((K.range _).1 ⟨v, rfl⟩)).2 _ (sc l) y w).1.contDiffWithinAt).2 ℝ V (ContinuousLinearMap.lsmul ℝ ℝ) (fun y => χ l y ^ 2)
        ⟨(P.test l).1, (P.test l).2.1.pow 2, fun y w => by simp only [(P.test l).2.2 y w, zero_pow two_ne_zero]⟩
  choose s hs using fun l => (K.range _).2 (R.2.2.2 (c l) (A l) _ (sc l) (P.sub l) (t l)).1
  have e : v = ∑ l, s l := K.inj (funext fun z => by
    rw [map_sum, Finset.sum_apply, ← one_smul ℝ (K.ι v z), ← P.sum z, Finset.sum_smul]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [hs, w451715.ext]
    by_cases w : z ∈ (c l).source
    · rw [Set.indicator_of_mem w, Set.indicator_of_mem w, ContinuousLinearMap.map_smul_of_tower, ← ((R.1 _ z).2 _ (sc l) w).1]
    · rw [Set.indicator_of_notMem w, Set.indicator_of_notMem w, zero_smul])
  have h := fun l => w796014.v122109 C K (sc l) (P.sub l) u (s l) (t l) (hs l)
  have q : ∀ (a : K.S) (b : Fin m → K.S), K.P.Q a (∑ l, b l) = ∑ l, K.P.Q a (b l) := fun a b => by simp only [w189363.Q, map_sum, inner_sum]
  clear hs t
  rw [e, map_sum, q, q, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun l _ => h l

end w675311.w776185
