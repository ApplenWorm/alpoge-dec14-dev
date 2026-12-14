import P.M44263

noncomputable section
namespace w439130.v240138
namespace w391727
open w563048.V IsLocalRing Polynomial IntermediateField Module TensorProduct
open scoped Classical Polynomial.Bivariate

variable {K L : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field L] [Algebra K L] [w523590 K L] {m : ℕ}
  {Q : Fin m → v921748 K L} {R : Subring K} {c : w289150 K L m} {W : ValuationSubring K}

omit [IsAlgClosed K] [CharZero K] [w523590 K L] in
theorem w957299 {U : ValuationSubring L} (h : w652623 W U) (a : K) :
    U.valuation (algebraMap K L a) < 1 ↔ W.valuation a < 1 := by
  rw [← ValuationSubring.mem_nonunits_iff, ← ValuationSubring.mem_nonunits_iff, ValuationSubring.mem_nonunits_iff_or,
    ValuationSubring.mem_nonunits_iff_or, ← map_inv₀, h, map_eq_zero]

theorem w657026 {F : Type} [Field F] (U : ValuationSubring F) {a b : F} (h : U.valuation (a - b) < 1) :
    U.valuation a < 1 ↔ U.valuation b < 1 :=
  ⟨fun e => by simpa using U.valuation.map_sub_lt e h, fun e => by simpa using U.valuation.map_add_lt h e⟩

theorem v638967 (h : w369088) (hW : ∀ q : ℚ, (q : K) ∈ W) {f : L} (tr : Transcendental K f)
    (hφ : c.φ ∈ ({f, f⁻¹} : Set L)) (g : c.w767388 W.toSubring Q) (w332852 : c.z ∈ w163803 W.toSubring c.φ)
    (lc : w163803 W.toSubring c.φ ≤ c.ring W.toSubring) {U : ValuationSubring L} (w085426 : w652623 W U) (w848800 : c.φ ∈ U)
    (hh : U.valuation (c.val c.h) = 1) :
    U.valuation (c.v294300 Q) < 1 ↔ ∃ j, v807956 W f U = v807956 W f (w404988 W (Q j)) := by
  have lw := h.w868155 K L W hW f tr
  have hs := (h.basic K L W hW).2.2.2.2
  have w013148 : w163803 W.toSubring c.φ ≤ U.toSubring := w528226 (fun a m => (w085426 a).2 m) w848800
  have w010438 : ∀ a ∈ W.toSubring, algebraMap K L a ∈ w163803 W.toSubring c.φ := fun a m => w422261 (w394308 m)
  have w425399 : c.φ ∈ w163803 W.toSubring c.φ := w422261 (w551681 rfl)
  have hB : c.val c.h ∈ w163803 W.toSubring c.φ := w510790 w010438 w425399 w332852 fun i j => (g.coeff i j).2
  have on : ∀ j, (Q j).1 c.φ ≤ 1 → (Q j).1 (c.val c.h)⁻¹ ≤ 1 → c.w538610 = some j := fun j a b => by
    by_contra n
    rw [map_inv₀, inv_le_one₀ ((Valuation.pos_iff _).2 g.ne)] at b
    exact (g.off j n).elim a.not_gt b.not_gt
  have w305471 : ∀ j y, (Q j).1 y ≤ 1 → (w404988 W (Q j)).valuation (y - algebraMap K L ((Q j).ev y)) < 1 := fun j y l => by
    have := (Q j).w350113 l
    exact ((hs (Q j)).2 _).2.2.2 ⟨this.le, by simp [((Q j).w406644 this.le).2 this]⟩
  constructor
  · intro l
    obtain ⟨j, e⟩ : ∃ j, c.w538610 = some j := Option.ne_none_iff_exists'.1 fun e => by simp [w289150.v294300, e] at l
    obtain ⟨w230757, hs⟩ := hs (Q j)
    have pt := (g.point j e).2.1
    have w441057 : c.ring W.toSubring ≤ U.toSubring := w624591 (fun a m => (w085426 a).2 m) w848800 (w013148 w332852) (w983392 U hh)
    have w480079 : c.ring W.toSubring ≤ (w404988 W (Q j)).toSubring := w199476.2 ⟨fun a m => (w230757 a).2 m,
      fun y m => (hs y).2.1.2 (pt y m)⟩
    obtain ⟨-, a, w986238, -, -, ha⟩ := h.w837537 K L m Q _ c g
    have key : ∀ y ∈ c.ring W.toSubring, U.valuation y = 1 ↔ (w404988 W (Q j)).valuation y = 1 := fun y m => by
      obtain ⟨l', w⟩ := (hs y).2.1.1 (w480079 m)
      obtain ⟨b, w779527⟩ := Ideal.mem_span_singleton'.1 ((ha ⟨_, sub_mem m (w394308 w)⟩).2 fun j' r => by
        obtain rfl : j = j' := Option.some.inj (e.symm.trans (on j' (r _ w987543.1) (r _ w987543.2.2)))
        exact (Q j).w350113 l')
      have w779527 : b.1 * a.1 = y - algebraMap K L ((Q j).ev y) := congrArg Subtype.val w779527
      have : U.valuation (y - algebraMap K L ((Q j).ev y)) < 1 := by
        rw [← w779527, map_mul, w986238]
        exact (mul_le_of_le_one_left' ((U.valuation_le_one_iff _).2 (w441057 b.2))).trans_lt l
      rw [w083515 U (w441057 m), w083515 _ (w480079 m), w657026 U this, w657026 _ (w305471 j y l'), w957299 w085426,
        w957299 w230757]
    refine ⟨j, Subring.ext fun x => ?_⟩
    rw [(lw U w085426).1 _ hφ w848800, (lw _ w230757).1 _ hφ (w480079 w987543.1)]
    exact exists_congr fun s => and_congr_right fun m => and_congr_left fun _ => key s (lc m)
  · rintro ⟨j, e⟩
    obtain ⟨w230757, hs⟩ := hs (Q j)
    have lo : ∀ y ∈ w163803 W.toSubring c.φ, y ∈ v807956 W f U := fun y m =>
      ((lw U w085426).1 _ hφ w848800 y).2 ⟨1, one_mem _, map_one _, by rwa [one_mul]⟩
    have le : ∀ y ∈ v807956 W f U, (Q j).1 y ≤ 1 ∧ (Q j).ev y ∈ W := fun y m =>
      (hs y).2.1.1 ((lw _ w230757).2.2.1 (e ▸ m))
    have φQ := le _ (lo _ w425399)
    have em := on j φQ.1 (le _ ((lw U w085426).2.2.2.1 _ (lo _ hB) hh)).1
    rw [show c.v294300 Q = c.φ - algebraMap K L ((Q j).ev c.φ) by simp [w289150.v294300, em]]
    exact (((lw _ w230757).2.2.2.2.2.2.2.1 U w085426).1 e.symm _ (e ▸ lo _ (sub_mem w425399 (w010438 _ φQ.2)))).2 (w305471 j _ φQ.1)

theorem inj (h : w369088) (hW : ∀ q : ℚ, (q : K) ∈ W) {φ : L} {V : v005280 L W} (hV : w037300 W φ = {V})
    {s : Set L} (hs : gen W.toSubring s = w163803 W.toSubring φ) [Algebra R W.toSubring] {E : Type} [Field E]
    [Algebra R E] (r : W.toSubring →ₐ[R] E) (hr : Function.Surjective r) (i : E →+* V.v760515)
    (hi : ∀ a, i (r a) = V.v040221 (algebraMap K L a))
    (e : W.toSubring ⊗[R] gen R s ≃+* gen W.toSubring s) (he : ∀ a y, (e (a ⊗ₜ y) : L) = algebraMap K L a * y)
    (le : gen R s ≤ V.V.toSubring) (Λ : E ⊗[R] gen R s →+* V.v760515)
    (hΛ : ∀ a y, Λ (a ⊗ₜ y) = i a * V.v040221 y) : Function.Injective Λ := by
  have w575652 : V ∈ w037300 W φ := hV ▸ rfl
  obtain ⟨-, val, -, tr⟩ := (h.basic K L W hW).2.2.1 V
  have cl := (h.closure K L W hW φ (tr φ w575652).1).2.2.2.2.1
  have le' : gen W.toSubring s ≤ V.V.toSubring := fun y m => ((cl y).1 (hs ▸ m)).2 V w575652
  let π := Algebra.TensorProduct.map r (AlgHom.id R (gen R s))
  have w020667 : Function.Surjective π := Algebra.TensorProduct.map_surjective _ _ hr Function.surjective_id
  have eq : ∀ t, Λ (π t) = V.v040221 (e t) := fun t => by
    induction t with
    | tmul a y => rw [he, V.w574632 ((V.above _).2 a.2) (le y.2), ← hi]; exact hΛ _ _
    | add a b ha hb => rw [map_add, map_add, map_add, ha, hb, ← V.w315292 (le' (e a).2) (le' (e b).2)]; rfl
  refine (injective_iff_map_eq_zero _).2 fun t ht => ?_
  obtain ⟨t, rfl⟩ := w020667 t
  rw [eq, V.w149667 (le' (e t).2)] at ht
  obtain ⟨a, ha⟩ := val (e t)
  rcases eq_or_ne a 0 with rfl | a0
  · have : e t = 0 := Subtype.ext (by simpa using ha)
    rw [e.map_eq_zero_iff.1 this, map_zero]
  have w308026 := (map_ne_zero (algebraMap K L)).2 a0
  have lt := (w957299 V.above a).1 (ha ▸ ht)
  have w841399 := (W.valuation_le_one_iff a).1 lt.le
  have : algebraMap K L a⁻¹ * e t ∈ gen W.toSubring s := hs.ge <| (cl _).2
    ⟨mul_mem (w422261 (w394308 trivial)) ((cl _).1 (hs.le (e t).2)).1, fun V' m => by
      rw [show V' = V by simpa [hV] using m]
      exact (V.V.valuation_le_one_iff _).1 (by rw [map_mul, ha, ← map_mul, map_inv₀, inv_mul_cancel₀ w308026, map_one])⟩
  obtain ⟨t', ht'⟩ := e.surjective ⟨_, this⟩
  have : t = (⟨a, w841399⟩ : W.toSubring) ⊗ₜ 1 * t' := e.injective (Subtype.ext (by
    rw [map_mul, Subring.coe_mul, he, ht']; simp [w308026]))
  have w575353 : r ⟨a, w841399⟩ = 0 := i.injective (by rw [hi, map_zero, V.w149667 ((V.above a).2 w841399), ← ha]; exact ht)
  rw [this, map_mul, Algebra.TensorProduct.map_tmul, w575353, zero_tmul, zero_mul]

end w391727
open w391727 w563048.V IsLocalRing

theorem w751152 (h : w369088) : w535222 := by
  intro K L _ _ _ _ _ _ W hW m Q d k Δ R d0 g
  obtain ⟨fin, w910061⟩ := (h.w946033 K L).2 m Q d k Δ
  obtain ⟨s, hs, up⟩ := fin R g
  have lc : ∀ {R b c}, Δ.w767388 R Q d k → c ∈ Δ.w961102 b → Δ.ring R b ≤ c.ring R := fun g m =>
    w199476.2 ⟨fun _ => w394308, Set.range_subset_iff.2 (g.w667821 _ _ m).2.2.2.1⟩
  refine ⟨fun b c m => ?_, fun w634755 w942729 V hV => ?_⟩
  · have g' := up ⊤ fun _ _ => trivial
    exact w334536 h (g'.w667821 b c m).2.1 ((g'.w667821 b c m).1 ▸ (g'.normal b).trans (lc g' m))
  have g' := up W.toSubring fun _ m => w634755 (hs m)
  have can := (h.canonical K L W hW m Q d k Δ d0 g').1
  obtain ⟨_, _, hb, hb', -⟩ := h.basic K L W hW
  obtain ⟨_, -, mv, -⟩ := hb V
  have hV' : ∀ b, w037300 W (Δ.φ b) = {V} := fun b => by
    cases b
    exacts [hV, (h.closure K L W hW _ g.tr).2.2.1.trans hV]
  have w575652 : ∀ b, V ∈ w037300 W (Δ.φ b) := fun b => hV' b ▸ rfl
  have w635617 : ∀ b, Δ.ring R b ≤ w163803 W.toSubring (Δ.φ b) := fun b => can b ▸ w095858 w634755 subset_rfl
  have le' : ∀ b, w163803 W.toSubring (Δ.φ b) ≤ V.V.toSubring := fun b => w528226 (fun a m => (V.above a).2 m) (w575652 b).1
  have le : ∀ b, Δ.ring R b ≤ V.V.toSubring := fun b => (w635617 b).trans (le' b)
  have w249025 : Δ.f ∈ V.V := (w575652 false).1
  have tr := fun b => (mv _).1 (w575652 b)
  have ex : ∀ b, (if b = true then (V.v040221 Δ.f)⁻¹ else V.v040221 Δ.f) = V.v040221 (Δ.φ b) := fun b => by
    cases b
    exacts [rfl, (V.w675989 (V.w341591.1 (w856254 (tr false)))).symm]
  have ch : ∀ b, ∀ c ∈ Δ.w961102 b, c.φ = Δ.φ b ∧ c.w767388 W.toSubring Q ∧ c.z ∈ w163803 W.toSubring (Δ.φ b) ∧
      w163803 W.toSubring (Δ.φ b) ≤ c.ring W.toSubring ∧ c.w755449 W.toSubring := fun b c m => by
    obtain ⟨a, ha, a', ha', e⟩ := w942729 b c m
    exact ⟨(g'.w667821 b c m).1, (g'.w667821 b c m).2.1, can b ▸ (g'.w667821 b c m).2.2.1, can b ▸ lc g' m,
      a, w095858 w634755 subset_rfl ha, a', w095858 w634755 subset_rfl ha', e⟩
  have w013148 : ∀ b P, P.1 (V.v040221 (Δ.φ b)) ≤ 1 → w163803 W.toSubring (Δ.φ b) ≤ (v782116.ring ⟨V, P⟩).toSubring :=
    fun b P l => w528226 (fun a m => ((hb' ⟨V, P⟩).1 a).2 m) (((hb' ⟨V, P⟩).2 _).2.1.2 ⟨(w575652 b).1, l⟩)
  refine ⟨⟨(residue W).comp (Subring.inclusion w634755), fun b => w987124 V (le b), V.v040221 Δ.f, tr false, fun b a => ?_,
    fun y y' n e => ?_, fun b => ?_, fun b Λ hΛ => ?_, fun b c m hh a O w766643 w986238 w628036 w726451 h1 => ?_⟩⟩
  · rw [w167915]; exact V.w369072 ⟨a, w634755 a.2⟩
  · rw [w167915, w167915, e, V.w574632 (le _ y'.2) (pow_mem w249025 n), V.w297342 w249025]
  · rw [ex]
    refine le_antisymm (w199476.2 ⟨fun a m => w422261 (w394308 m), ?_⟩) fun y₀ m₀ => ?_
    · rintro _ ⟨y, rfl⟩
      refine ((h.closure _ _ ⊤ (fun _ => trivial) _ (tr b)).2.2.2.1 _).2 fun P l => ?_
      rw [w167915]
      exact (((hb' ⟨V, P⟩).2 _).2.1.1 (w013148 b P l (w635617 b y.2))).2
    · obtain ⟨β, hβ, e⟩ := g'.cover b
      obtain ⟨y, m, rfl⟩ := v666667 V h hW (w575652 b) _ (ch b) β (fun c => can b ▸ hβ c) e m₀
      have : Δ.ring W.toSubring b ≤ ((gen (⊤ : Subring (ResidueField W)) (Set.range (w987124 V (le b)))).comap
          (residue V.V)).map V.V.subtype := w199476.2 ⟨fun a m => ⟨V.v926054 ⟨a, m⟩,
            w394308 (a := residue W ⟨a, m⟩) trivial, rfl⟩, fun y m =>
              ⟨⟨y, le b (w551681 m)⟩, w551681 ⟨⟨y, w551681 m⟩, rfl⟩, rfl⟩⟩
      obtain ⟨y', m', rfl⟩ := this (can b ▸ m)
      exact V.w932263 y' ▸ m'
  · let _ := (Subring.inclusion w634755).toAlgebra
    let _ := ((residue W).comp (Subring.inclusion w634755)).toAlgebra
    obtain ⟨e, he⟩ := w910061 R W.toSubring g w634755 (fun _ => rfl) (Set.range fun i => Δ.e i / Δ.u b) (by cases b <;> simp)
    exact inj (R := R) h hW (hV' b) (can b) ⟨residue W, fun _ => rfl⟩ (residue_surjective (R := W))
      (algebraMap _ _) (fun a => (V.w369072 ⟨a, a.2⟩).symm) e he (le b) Λ fun a y => by rw [hΛ, w167915]
  · obtain ⟨w607904, gc, w332852, l, -⟩ := ch b c m
    rw [ex] at w726451
    rw [w167915] at h1 ⊢
    rcases eq_or_ne O ⊤ with rfl | top
    · refine iff_of_false (fun l => ?_) ?_
      · rw [← ValuationSubring.mem_nonunits_iff, ValuationSubring.mem_nonunits_iff_or, w986238] at l
        have l := l.resolve_right (not_not.2 trivial)
        rw [V.w149667 (w986238 ▸ le b a.2), w289150.v294300] at l
        cases e : c.w538610 with
        | none => simp [e] at l
        | some j => rw [e, w607904] at l; exact l.not_ge ((w575652 b).2 _)
      · rintro ⟨j, P, e, -⟩
        have : P.1 P.u⁻¹ ≤ 1 := show P.u⁻¹ ∈ P.1.valuationSubring from e ▸ trivial
        rw [map_inv₀, inv_le_one₀ ((Valuation.pos_iff _).2 (w802482 P))] at this
        exact this.not_gt (w866409 P)
    obtain ⟨P, hP⟩ := w336342 O top w628036
    obtain rfl : O = P.1.valuationSubring := ValuationSubring.ext _ _ hP
    have eqv := P.1.isEquiv_valuation_valuationSubring
    obtain ⟨w085426, hU⟩ := hb' ⟨V, P⟩
    have := v638967 h hW g.tr (by rw [w607904]; cases b <;> simp [w194980.φ]) gc (w607904 ▸ w332852) (w607904 ▸ l) w085426
      (w607904 ▸ (hU _).2.1.2 ⟨(w575652 b).1, w726451⟩) (w766643 ▸ (w083515 _ (w013148 b P w726451 (w635617 b hh.2))).2 fun l =>
        (eqv.lt_one_iff_lt_one.1 ((hU _).2.2.1 l).2).ne h1)
    rw [← w986238, (hU _).2.2, and_iff_right (show a.1 ∈ V.V from le b a.2)] at this
    refine (eqv.lt_one_iff_lt_one.symm.trans this).trans (exists_congr fun j => ⟨fun e => ⟨P, rfl, e⟩, ?_⟩)
    rintro ⟨P', e, e'⟩
    obtain rfl : P = P' := v921748.w817781 fun f l => show f ∈ P'.1.valuationSubring from e ▸ l
    exact e'

end w439130.v240138
