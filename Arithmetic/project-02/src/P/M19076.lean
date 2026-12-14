import P.M35039

namespace w439130.v240138.w357451
open w563048.V IsLocalRing Polynomial w192637 TensorProduct
variable {K L : Type} [Field K] [Field L] [Algebra K L] {W : ValuationSubring K}

noncomputable def w837005 (S : Set (v005280 L W)) (C : Subring L) (h : ∀ V ∈ S, ∀ x ∈ C, x ∈ V.V) :
    C →+ ∀ V : S, V.1.v760515 where
  toFun x V := V.1.v040221 x
  map_zero' := funext fun V => V.1.w156057
  map_add' x y := funext fun V => V.1.w315292 (h _ V.2 _ x.2) (h _ V.2 _ y.2)

theorem w048352 (V : v005280 L W) (a : W) {x : L} (hx : x ∈ V.V) :
    V.v040221 (algebraMap K L a * x) = residue W a • V.v040221 x := by
  rw [V.w574632 ((V.above _).2 a.2) hx, V.w369072, Algebra.smul_def]

noncomputable def w686829 (S : Set (v005280 L W)) (s : Set L) (h : ∀ V ∈ S, ∀ x ∈ gen W.toSubring s, x ∈ V.V) :
    Submodule (ResidueField W) (∀ V : S, V.1.v760515) :=
  { (w837005 S _ h).range with
    smul_mem' := by
      rintro c _ ⟨x, rfl⟩
      obtain ⟨a, rfl⟩ := residue_surjective c
      exact ⟨⟨_, mul_mem (w394308 a.2) x.2⟩, funext fun V => w048352 V.1 a (h _ V.2 _ x.2)⟩ }

theorem w416346 {S : Set (v005280 L W)} {s : Set L} {h : ∀ V ∈ S, ∀ x ∈ gen W.toSubring s, x ∈ V.V}
    {y : ∀ V : S, V.1.v760515} : y ∈ w686829 S s h ↔ ∃ x ∈ gen W.toSubring s, ∀ V : S, V.1.v040221 x = y V :=
  ⟨fun ⟨x, e⟩ => ⟨x, x.2, congrFun e⟩, fun ⟨x, hx, e⟩ => ⟨⟨x, hx⟩, funext e⟩⟩

theorem w559971 {R : Subring K} (hR : R ≤ W.toSubring) {Ω : Type} [Field Ω] [Algebra R Ω]
    [Algebra (ResidueField W) Ω]
    (c : ∀ a : R, algebraMap (ResidueField W) Ω (residue W ⟨a, hR a.2⟩) = algebraMap R Ω a)
    (S : Set (v005280 L W)) (s : Set L) (h : ∀ V ∈ S, ∀ x ∈ gen R s, x ∈ V.V) :
    ∃ Φ : Ω ⊗[R] gen R s →+ Ω ⊗[ResidueField W] ∀ V : S, V.1.v760515, ∀ ω x, Φ (ω ⊗ₜ x) = ω ⊗ₜ fun V => V.1.v040221 x := by
  refine ⟨liftAddHom ((AddMonoidHom.compHom' (w837005 S _ h)).comp (LinearMap.toAddMonoidHom'.comp
    (TensorProduct.mk (ResidueField W) Ω _).toAddMonoidHom)) fun r ω x => ?_, fun ω x => rfl⟩
  change (r • ω) ⊗ₜ[ResidueField W] w837005 S _ h x = ω ⊗ₜ w837005 S _ h (r • x)
  rw [Algebra.smul_def r ω, ← c, ← Algebra.smul_def, smul_tmul]
  exact congrArg _ (funext fun V => (w048352 V.1 ⟨r, hR r.2⟩ (h _ V.2 _ x.2)).symm)

variable [IsAlgClosed K] [CharZero K] [w523590 K L]

theorem w997823 (h : w324517) (hW : ∀ q : ℚ, (q : K) ∈ W) {φ x : L} (hφ : Transcendental K φ)
    (hx : x ∈ w163803 W.toSubring φ) (h0 : ∀ V ∈ w037300 W φ, V.v040221 x = 0) :
    ∃ a : W, residue W a = 0 ∧ ∃ y ∈ w163803 W.toSubring φ, x = algebraMap K L a * y := by
  obtain ⟨fin, ne, -, -, c1, -⟩ := h.closure K L W hW _ hφ
  choose a ha using fun V => ((h.basic K L W hW).2.2.1 V).2.1 x
  obtain ⟨V, hV, hm⟩ := Set.exists_max_image _ (fun V => W.valuation (a V)) fin ne
  obtain ⟨h1, h2⟩ := (c1 x).1 hx
  rcases eq_or_ne x 0 with rfl | x0
  · exact ⟨0, map_zero _, 0, zero_mem _, (mul_zero _).symm⟩
  have a0 : algebraMap K L (a V) ≠ 0 := fun e => x0 (by simpa [e] using ha V)
  have lt := (V.w149667 (h2 V hV)).1 (h0 V hV)
  rw [ha] at lt
  have mem := (V.V.valuation_le_one_iff _).1 lt.le
  refine ⟨⟨a V, (V.above _).1 mem⟩, ?_, algebraMap K L (a V)⁻¹ * x, (c1 _).2 ⟨mul_mem (w264471 trivial) h1,
    fun V' hV' => ?_⟩, by rw [map_inv₀, mul_inv_cancel_left₀ a0]⟩
  · apply (algebraMap (ResidueField W) V.v760515).injective
    rw [← V.w369072, map_zero]
    exact (V.w149667 mem).2 lt
  · rw [← V'.V.valuation_le_one_iff, map_mul, ha, ← map_mul, ← map_mul, V'.V.valuation_le_one_iff, V'.above,
      ← W.valuation_le_one_iff, map_mul, map_inv₀]
    exact inv_mul_le_one_of_le₀ (hm V' hV') zero_le

theorem v733743 (h : w324517) (hW : ∀ q : ℚ, (q : K) ∈ W) {f x y : L} (hf : Transcendental K f)
    (hx : x ∈ w163803 W.toSubring f) (hy : y ∈ w163803 W.toSubring f⁻¹) (e : ∀ V ∈ w037300 W f, V.v040221 x = V.v040221 y) :
    ∃ c, ∀ V ∈ w037300 W f, V.v040221 x = algebraMap (ResidueField W) V.v760515 c := by
  obtain ⟨-, ⟨V₀, h₀⟩, inv, -⟩ := h.closure K L W hW _ hf
  obtain ⟨_, _, hc, hb, -⟩ := h.basic K L W hW
  have key : ∀ U : ValuationSubring L, ∃ φ ∈ ({f, f⁻¹} : Set L), φ ∈ U ∧ ∃ z ∈ w163803 W.toSubring φ,
      ∀ V ∈ w037300 W f, z ∈ V.V ∧ V.v040221 z = V.v040221 x := fun U => (U.mem_or_inv_mem f).elim
    (fun m => ⟨f, by simp, m, x, hx, fun V hV => ⟨w528226 V.above hV.1 hx, rfl⟩⟩)
    fun m => ⟨f⁻¹, by simp, m, y, hy, fun V hV => ⟨w528226 V.above (inv.ge hV).1 hy, (e V hV).symm⟩⟩
  have const : ∀ V ∈ w037300 W f, ∃ c, algebraMap (ResidueField W) V.v760515 c = V.v040221 x := fun V hV => by
    have := (hc V).1
    by_contra c
    have tr : Transcendental (ResidueField W) (V.v040221 x) := w148549.2 c
    obtain ⟨P, hP⟩ := w141057 (t := (V.v040221 x)⁻¹) (fun c => tr (IsAlgebraic.inv_iff.1 c)) 0
    obtain ⟨φ, -, m, z, hz, hz'⟩ := key (v782116.ring ⟨V, P⟩)
    have le : P.1 (V.v040221 z) ≤ 1 := (((hb ⟨V, P⟩).2 z).2.1.1 (w528226 (hb _).1 m hz)).2
    rw [(hz' V hV).2] at le
    rw [map_zero, sub_zero, map_inv₀, inv_lt_one₀ (zero_lt_iff.2 ((_root_.map_ne_zero _).2
      fun e => c ⟨0, by rw [e, map_zero]⟩))] at hP
    exact hP.not_ge le
  obtain ⟨c, hc₀⟩ := const V₀ h₀
  obtain ⟨a, rfl⟩ := residue_surjective c
  have := h.connected K L W hW f hf {V ∈ w037300 W f | V.v040221 x = algebraMap (ResidueField W) V.v760515 (residue W a)}
    (Set.sep_subset _ _) ⟨V₀, h₀, hc₀.symm⟩ fun b b' m m' l => ⟨m', ?_⟩
  · exact ⟨_, fun V hV => (this.ge hV).2⟩
  obtain ⟨φ, hφ, w145733, z, hz, hz'⟩ := key b.ring
  obtain ⟨l1, -, -, -, -, -, -, w079641, -⟩ := h.w868155 K L W hW f hf b.ring (hb b).1
  have r : ∀ V ∈ w037300 W f, V.v040221 (z - algebraMap K L a) = V.v040221 x - algebraMap (ResidueField W) V.v760515 (residue W a) :=
    fun V hV => by rw [V.w286203 (hz' V hV).1 ((V.above _).2 a.2), (hz' V hV).2, V.w369072]
  have := ((w079641 _ (hb b').1).1 l (z - algebraMap K L a) ((l1 φ hφ w145733 _).2 ⟨1, one_mem _, map_one _, by
    rw [one_mul]; exact sub_mem hz (w264471 a.2)⟩)).2 (((hb b).2 _).2.2.2
      ⟨sub_mem (hz' _ m.1).1 ((b.1.above _).2 a.2), by rw [r _ m.1, m.2, sub_self, map_zero]; exact zero_lt_one⟩)
  have lt := (((hb b').2 _).2.2.1 this).2
  obtain ⟨c, hc'⟩ := const _ m'
  rw [r _ m'] at lt
  rw [← w820652 b'.2 (a := c) (by rw [hc', sub_self, map_zero]; exact zero_lt_one) lt, hc']

end w439130.v240138.w357451
