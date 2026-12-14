import P.M33989
import P.M10538
set_option autoImplicit false

noncomputable section
namespace w258468.w838288.W
open Set IntermediateField w803620 w258468.W
open w955610 (Over)
open scoped Classical
variable {k F K : Type} [Field k] [Field F] [Field K] [Algebra k K]

theorem w121142 {σ τ : Type} [Fintype σ] [DecidableEq σ] [Fintype τ] [DecidableEq τ] {T : Set K} {A : Finset K} {β : K} {h : σ → K} (c : w873598 k T A β h) (ε : τ ≃ σ) :
    w873598 k T A β (h ∘ ε) :=
  ⟨⟨c.mem.1, c.mem.2.1, fun i => c.mem.2.2 (ε i)⟩, fun O o m b x p => c.unit O o m b x (p.imp_right fun ⟨i, e⟩ => ⟨ε i, e⟩),
    c.w107538.elim fun D d => ⟨D ∘ ε, w253920 d.1 ε, fun i => d.2 (ε i)⟩⟩

variable [CharZero k] [Algebra k F] [Algebra F K] [IsScalarTower k F K]
theorem w275343 {O : ValuationSubring K} (o : Over k O) : Over k (O.comap (algebraMap F K)) := fun c => by
  rw [ValuationSubring.mem_comap, ← IsScalarTower.algebraMap_apply]
  exact o c

theorem w667821 (w342257 : w560818) (w457624 : w296086) (w758666 : w300620) (w676138 : w803620.w846000) {n : ℕ} {u w : K} {S T : Set F} {A : Finset F} {β : F} {h : Fin n → F} {A' : Finset K}
    (w731930 : Transcendental F w) (top : adjoin F {w} = ⊤) (w585824 : u = w ∨ u = w⁻¹) (hS : ∀ b ∈ S, b ≠ 0 → b ∈ T) (w130284 : w873598 k T A β h)
    (hA : ∀ y, y ∈ A' ↔ y = w ∨ y = algebraMap F K β * w ∨ (∃ c ∈ A, algebraMap F K c = y) ∨ ∃ b ∈ S, u / (u - algebraMap F K b) = y) :
    w873598 k (algebraMap F K '' T ∪ (fun b => u - algebraMap F K b) '' S) A' (algebraMap F K β * w) (Sum.elim (algebraMap F K ∘ h) fun _ : Fin 1 => w) := by
  have w579066 : w ≠ 0 := fun e => w731930 (e ▸ isAlgebraic_zero)
  have w753228 : Transcendental F u := by
    rcases w585824 with rfl | rfl
    exacts [w731930, fun a => w731930 (IsAlgebraic.inv_iff.1 a)]
  have ub : ∀ b, u - algebraMap F K b ≠ 0 := fun b e => w753228 (sub_eq_zero.1 e ▸ isAlgebraic_algebraMap b)
  have w564077 : algebraMap F K β ≠ 0 := (map_ne_zero _).2 w130284.mem.2.1
  have m1 : w ∈ A' := (hA _).2 (.inl rfl)
  have w894543 : ∀ c ∈ A, algebraMap F K c ∈ A' := fun c m => (hA _).2 (.inr (.inr (.inl ⟨c, m, rfl⟩)))
  have w258653 : ∀ b ∈ S, u / (u - algebraMap F K b) ∈ A' := fun b m => (hA _).2 (.inr (.inr (.inr ⟨b, m, rfl⟩)))
  have w005041 : ∀ i, Sum.elim (algebraMap F K ∘ h) (fun _ : Fin 1 => w) i ∈ A' := fun i => by
    cases i with
    | inl i => exact w894543 _ (w130284.mem.2.2 i)
    | inr i => exact m1
  have up : ∀ c, w231743 k A c → w231743 k A' (algebraMap F K c) := fun c p O o m => p (O.comap (algebraMap F K)) (w275343 o) fun b q => m _ (w894543 b q)
  refine ⟨⟨(hA _).2 (.inr (.inl rfl)), mul_ne_zero w564077 w579066, w005041⟩, fun O o m b => ?_, ?_⟩
  · have w285451 : O.valuation w = 1 := w951490 (m _ m1) (m _ (w894543 _ w130284.mem.1)) (by rw [mul_comm]; exact b)
    have w525842 : ∀ τ ∈ T ∪ range h, O.valuation (algebraMap F K τ) = 1 := fun τ p => (w427383 _).1
      (w130284.unit (O.comap (algebraMap F K)) (w275343 o) (fun c q => m _ (w894543 c q)) ((w427383 _).2 (w951490 (m _ (w894543 _ w130284.mem.1)) (m _ m1) b)) τ p)
    have w654060 : O.valuation u = 1 := by
      rcases w585824 with e | e
      · rw [e, w285451]
      · rw [e, map_inv₀, w285451, inv_one]
    rintro _ ((⟨τ, p, rfl⟩ | ⟨c, p, rfl⟩) | ⟨i | i, rfl⟩)
    · exact w525842 τ (.inl p)
    · have w752463 : algebraMap F K c ∈ O := by
        by_cases z : c = 0
        · rw [z, map_zero]
          exact zero_mem _
        · exact (v863990.1 (w525842 c (.inl (hS c p z)))).2.1
      exact w951490 (sub_mem (v863990.1 w654060).2.1 w752463) (m _ (w258653 c p)) (by rw [mul_div_cancel₀ _ (ub c)]; exact w654060)
    · exact w525842 _ (.inr ⟨i, rfl⟩)
    · exact w285451
  obtain ⟨D, w900527, hD⟩ := w130284.w107538
  have fg : v021549 k K := v021549.trans w900527.fg ⟨{w}, by rw [Finset.coe_singleton]; exact top⟩
  obtain ⟨D', w608077, -⟩ := (w676138 k K fg _ _ (w398686 w900527.tb (w131110 w731930 top))).1
  obtain ⟨s, hs⟩ : ∃ s : Set K, ∀ y, y ∈ s ↔ y = w ∨ (∃ c, w231743 k A c ∧ algebraMap F K c = y) ∨ ∃ b ∈ S, u / (u - algebraMap F K b) = y := ⟨_, fun _ => Iff.rfl⟩
  have r1 : w ∈ Algebra.adjoin k s := Algebra.subset_adjoin ((hs _).2 (.inl rfl))
  have r2 : ∀ c, w231743 k A c → algebraMap F K c ∈ Algebra.adjoin k s := fun c p => Algebra.subset_adjoin ((hs _).2 (.inr (.inl ⟨c, p, rfl⟩)))
  have w080042 : ∀ b ∈ S, u / (u - algebraMap F K b) ∈ Algebra.adjoin k s := fun b p => Algebra.subset_adjoin ((hs _).2 (.inr (.inr ⟨b, p, rfl⟩)))
  have w365380 : ∀ y ∈ A', y ∈ Algebra.adjoin k s := fun y p => by
    rcases (hA y).1 p with rfl | rfl | ⟨c, q, rfl⟩ | ⟨b, q, rfl⟩
    exacts [r1, mul_mem (r2 β fun _ _ m => m β w130284.mem.1) r1, r2 c fun _ _ m => m c q, w080042 b q]
  have w294984 : adjoin k (Algebra.adjoin k s : Set K) = ⊤ := w887455 top _ (fun c => by
    obtain ⟨d, d0, p⟩ := den w900527.tb.isAlgebraic c
    have q : ∀ O : ValuationSubring F, (∀ b ∈ A, b ∈ O) → ∀ a ∈ range h, a ∈ O := fun O m _ ⟨i, e⟩ => e ▸ m _ (w130284.mem.2.2 i)
    have := div_mem (subset_adjoin k _ (r2 (d * c) fun O o m => (p O o (q O m)).2)) (subset_adjoin k _ (r2 d fun O o m => (p O o (q O m)).1))
    rwa [← map_div₀, mul_div_cancel_left₀ _ d0] at this) (subset_adjoin k _ r1)
  have key : ∀ δ : Derivation k K K, (δ w = w ∨ δ w = 0) → (∀ c, ∃ c', δ (algebraMap F K c) = algebraMap F K c' ∧ (w231743 k A c → w231743 k A c') ∧ (c = β ∨ c ∈ T → w231743 k A (c' / c))) →
      w231743 k A' (δ (algebraMap F K β * w) / (algebraMap F K β * w)) ∧ ∀ a, w231743 k A' a → w231743 k A' (δ a) := fun δ p1 p2 => by
    refine ⟨fun O o m => ?_, fun a ia => w342257 k K fg _ _ D' w608077 A' (w475185 (range_subset_iff.2 w005041) w608077.tb.isAlgebraic_field) _ fun O pa => ?_⟩
    · obtain ⟨c', e, -, q⟩ := p2 β
      have : δ (algebraMap F K β * w) / (algebraMap F K β * w) = δ w / w + algebraMap F K (c' / β) := by
        rw [δ.leibniz, e, map_div₀, smul_eq_mul, smul_eq_mul]
        field_simp
      rw [this]
      refine add_mem ?_ (up _ (q (.inl rfl)) O o m)
      rcases p1 with p | p
      · rw [p, div_self w579066]
        exact one_mem _
      · rw [p, zero_div]
        exact zero_mem _
    have o : Over k O := pa.2.elim fun _ q => q.elim fun _ q => w700363 q.1
    obtain ⟨e, he⟩ := w080424 δ w579066 w585824 p1
    refine (w457624 k K fg _ A' O δ pa).1 (Algebra.adjoin k s) w365380 w294984 (fun x m => ⟨v121055 o (fun y w660904 => ?_) m, w006465 δ (fun y w660904 => ?_) m⟩) a trivial (ia O o pa.1)
    · rcases (hs y).1 w660904 with rfl | ⟨c, q, rfl⟩ | ⟨b, q, rfl⟩
      exacts [pa.1 _ m1, up c q O o pa.1, pa.1 _ (w258653 b q)]
    rcases (hs y).1 w660904 with e' | ⟨c, q, rfl⟩ | ⟨b, q, rfl⟩
    · rw [e']
      rcases p1 with p | p
      · rw [p]
        exact r1
      · rw [p]
        exact zero_mem _
    · obtain ⟨c', e, r, -⟩ := p2 c
      rw [e]
      exact r2 _ (r q)
    obtain ⟨l, l1, w079641⟩ : ∃ l ∈ Algebra.adjoin k s, δ (algebraMap F K b) = l * algebraMap F K b := by
      by_cases z : b = 0
      · exact ⟨0, zero_mem _, by rw [z, map_zero, map_zero, mul_zero]⟩
      · obtain ⟨c', e, -, r⟩ := p2 b
        exact ⟨_, r2 _ (r (.inr (hS b q z))), by rw [e, ← map_mul, div_mul_cancel₀ _ z]⟩
    rw [v974390 δ (ub b) he w079641]
    exact mul_mem (mul_mem (w080042 b q) (sub_mem (w080042 b q) (one_mem _))) (sub_mem l1 (intCast_mem _ e))
  refine ⟨D', w608077, fun i => ?_⟩
  have du := w608077.dual i (.inr 0)
  cases i with
  | inl i =>
    refine key (algebraMap F K (h i) • D' (.inl i)) (.inr ?_) fun c => ⟨h i * D i c, ?_, (hD i).2 c, ?_⟩
    · exact (congrArg (algebraMap F K (h i) * ·) (du.trans (if_neg Sum.inl_ne_inr))).trans (mul_zero _)
    · exact (congrArg (algebraMap F K (h i) * ·) ((w900527.v929462 w608077 c).1 i)).trans (map_mul _ _ _).symm
    · rintro (rfl | m)
      exacts [(hD i).1, (w758666 k F w900527.fg _ h D w900527 T A β w130284).1 i c m]
  | inr i =>
    refine key (w • D' (.inr i)) (.inl ?_) fun c => ⟨0, ?_, fun _ O _ _ => zero_mem O, fun _ O _ _ => by rw [zero_div]; exact zero_mem O⟩
    · exact (congrArg (w * ·) (du.trans (if_pos (congrArg _ (Subsingleton.elim _ _))))).trans (mul_one _)
    · exact (congrArg (w * ·) ((w900527.v929462 w608077 c).2 i)).trans ((mul_zero _).trans (map_zero _).symm)

theorem w130539 (w342257 : w258468.W.w560818) (w457624 : w258468.W.w296086) (w758666 : w258468.W.w300620) (w676138 : w803620.w846000) : w258468.W.w928547 := by
  intro k F K _ _ _ _ _ _ _ _ n t S T Ξ tt top ne hS w321856 j G O o
  obtain ⟨A, β, h, w595423, w925767, w130284⟩ := w321856 (O.comap (algebraMap F K)) (w275343 o)
  obtain ⟨a₀, m₀, w544947⟩ := S.exists_min_image (fun a => O.valuation (t - algebraMap F K a)) ne
  obtain ⟨u, hu⟩ : ∃ u, u = t - algebraMap F K a₀ := ⟨_, rfl⟩
  have w012213 : ∀ a, u - algebraMap F K (a - a₀) = t - algebraMap F K a := fun a => by rw [hu, map_sub]; ring
  have w753228 : Transcendental F u := fun a => tt (by
    have := a.add (isAlgebraic_algebraMap a₀)
    rwa [hu, sub_add_cancel] at this)
  have w392862 : u ∈ G := .inr (.inl ⟨a₀, m₀, hu.symm⟩)
  obtain ⟨w, w090870, w585824, w289551⟩ : ∃ w ∈ O, (u = w ∨ u = w⁻¹) ∧ ∃ p ∈ G, ∃ q ∈ G, w = p / q := by
    rcases O.mem_or_inv_mem u with m | m
    · exact ⟨u, m, .inl rfl, u, w392862, 1, .inl rfl, (div_one u).symm⟩
    · exact ⟨u⁻¹, m, .inr (inv_inv u).symm, 1, .inl rfl, u, w392862, (one_div u).symm⟩
  have w731930 : Transcendental F w := fun a => w753228 (by
    rcases w585824 with e | e
    · exact e ▸ a
    · exact e ▸ a.inv)
  have top' : adjoin F {w} = ⊤ := top_unique (top.ge.trans (adjoin_simple_le_iff.2 (by
    have m : u ∈ adjoin F {w} := by
      rcases w585824 with e | e
      · exact e ▸ mem_adjoin_simple_self F _
      · rw [e]
        exact inv_mem (mem_adjoin_simple_self F w)
    have := add_mem m (IntermediateField.algebraMap_mem _ a₀)
    rwa [hu, sub_add_cancel] at this)))
  obtain ⟨A', hA⟩ : ∃ A' : Finset K, ∀ y, y ∈ A' ↔ y = w ∨ y = algebraMap F K β * w ∨ (∃ c ∈ A, algebraMap F K c = y) ∨
      ∃ b ∈ (· - a₀) '' (S : Set F), u / (u - algebraMap F K b) = y :=
    ⟨insert w (insert (algebraMap F K β * w) (A.image (algebraMap F K) ∪ (S.image (· - a₀)).image fun b => u / (u - algebraMap F K b))), fun y => by
      simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_image, mem_image, Finset.mem_coe]⟩
  have c := w121142 (w667821 w342257 w457624 w758666 w676138 w731930 top' w585824 (T := T) (by
    rintro _ ⟨a, m, rfl⟩ z
    exact hS a m a₀ m₀ (sub_ne_zero.1 z)) w130284 hA) (finSumFinEquiv (m := n) (n := 1)).symm
  rw [image_image, funext w012213] at c
  obtain ⟨p, w076372, q, w063175, e⟩ := w289551
  refine ⟨A', _, _, fun y m => ?_, fun y m => ?_, c⟩
  · rcases (hA y).1 m with rfl | rfl | ⟨x, r, rfl⟩ | ⟨_, ⟨a, r, rfl⟩, rfl⟩
    · exact ⟨1, .inl rfl, p, w076372, q, w063175, by rw [map_one, one_mul]; exact e⟩
    · exact ⟨β, .inr (w595423 w130284.mem.1), p, w076372, q, w063175, by rw [e, mul_div_assoc]⟩
    · exact ⟨x, .inr (w595423 r), 1, .inl rfl, 1, .inl rfl, by rw [mul_one, div_one]⟩
    · exact ⟨1, .inl rfl, u, w392862, _, .inr (.inl ⟨a, r, (w012213 a).symm⟩), by rw [map_one, one_mul]⟩
  · rcases (hA y).1 m with rfl | rfl | ⟨x, r, rfl⟩ | ⟨_, ⟨a, r, rfl⟩, rfl⟩
    · exact w090870
    · exact mul_mem (w925767 β w130284.mem.1) w090870
    · exact w925767 x r
    · beta_reduce
      rw [w012213, ← O.valuation_le_one_iff, map_div₀, hu]
      exact div_le_one_of_le₀ (w544947 a r) zero_le

end w258468.w838288.W
