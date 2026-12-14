import P.M39909
import P.M67620

namespace w439130.v240138.w749911
open w563048.V IsLocalRing Module Polynomial
open scoped Classical
variable {K L : Type} [Field K] [Field L] [Algebra K L] {W : ValuationSubring K} {m : ℕ} {Q : Fin m → v921748 K L}
  {d : Derivation K L L} {C : w385141 K L} {f η : L} {n : ℕ} {e : Fin n → L}

theorem w759782.v159054 (H : w759782 W Q d C f η) : Transcendental K f := H.w050328.elim fun ν _ => ν.tr

theorem w517660 {R : Subring K} (e : Fin n → L) (i : Fin n) : w130144 R e (e i) :=
  ⟨Pi.single i 1, fun j => by rw [Pi.single_apply]; split_ifs; exacts [one_mem _, zero_mem _], by
    simp [Pi.single_apply]⟩

variable [IsAlgClosed K] [w523590 K L]

theorem w759782.v674953 (H : w759782 W Q d C f η) (y : L) :
    η * y ∈ w169090 (16 • (C + ∑ j, v749107 (Q j))) ↔ y ∈ w169090 (2 • (w269440 K f)⁻) := by
  rcases eq_or_ne y 0 with rfl | w253539
  · simp
  · rw [w756711 w253539, w756711 (mul_ne_zero H.ne w253539), w837436 H.ne w253539, ← H.div, add_comm (w269440 K η) (w269440 K y), add_assoc]

theorem w956489 {P : v921748 K L} (hP : P.1 f ≤ 1) : (2 • (w269440 K f)⁻) P = 0 := by
  have := (P.w866371 f).2 hP
  rw [← w042603] at this
  simp [negPart_def, this]

theorem w759782.v371670 (H : w759782 W Q d C f η) : w153433 W d 16 (C + ∑ j, v749107 (Q j)) f η :=
  ⟨H.unit, fun P hP => by
    rw [eq_neg_iff_add_eq_zero, ← w042603, ← Finsupp.add_apply, H.div, w956489 hP]⟩

variable [CharZero K] (h : w502388) (hW : ∀ q : ℚ, (q : K) ∈ W)
include h hW

theorem w866282 (tr : Transcendental K f) {x : L} (hx : x ∈ w169090 (2 • (w269440 K f)⁻))
    (hV : ∀ V ∈ w037300 W f, x ∈ V.V) : x ∈ w163803 W.toSubring f := by
  obtain ⟨-, -, -, a, b, -⟩ := h.closure K L W hW f tr
  refine (b x).2 ⟨(a x).2 fun P hP => ?_, hV⟩
  have := w459524.1 hx P
  rwa [w956489 hP] at this

theorem w759782.w497753 (H : w759782 W Q d C f η) (hs : ∀ y, w130144 W.toSubring e y ↔
    y ∈ w169090 (16 • (C + ∑ j, v749107 (Q j))) ∧ ∀ V ∈ w037300 W f, y / η ∈ V.V) :
    gen W.toSubring (Set.range fun i => e i / η) = w163803 W.toSubring f := by
  obtain ⟨ν, -, deg⟩ := H.w050328
  refine le_antisymm (w199476.2 ⟨fun a ha => w422261 _ _ (w394308 ha), ?_⟩)
    ((h.generate K L W hW f m Q ν deg).trans (w199476.2 ⟨fun a ha => w394308 ha, fun x hx => ?_⟩))
  · rintro _ ⟨i, rfl⟩
    obtain ⟨a, b⟩ := (hs _).1 (w517660 e i)
    exact w866282 h hW ν.tr ((H.v674953 _).1 (by rwa [mul_div_cancel₀ _ H.ne])) b
  · obtain ⟨a, ha, c⟩ := (hs (η * x)).2 ⟨(H.v674953 x).2 hx.1, by
      rw [mul_div_cancel_left₀ _ H.ne]; exact hx.2⟩
    have : x = ∑ i, algebraMap K L (a i) * (e i / η) := by
      rw [← mul_div_cancel_left₀ x H.ne, c, Finset.sum_div]
      simp only [Algebra.smul_def, mul_div_assoc]
    rw [this]
    exact sum_mem fun i _ => mul_mem (w394308 (ha i)) (w551681 ⟨i, rfl⟩)

theorem v666667 (tr : Transcendental K f) {s : Set L} (hs : gen W.toSubring s = w163803 W.toSubring f) :
    w163803 (⊤ : Subring K) f ≤ gen (⊤ : Subring K) s := fun x hx => by
  obtain ⟨fin, -, -, -, b, -⟩ := h.closure K L W hW f tr
  have : ∀ V : v005280 L W, ∃ a ∈ W, a ≠ 0 ∧ algebraMap K L a * x ∈ V.V := fun V => by
    by_cases c : x ∈ V.V
    · exact ⟨1, one_mem _, one_ne_zero, by simpa using c⟩
    obtain ⟨a, ha⟩ := ((h.basic K L W hW).2.2.1 V).2.1 x
    have w173738 : a ∉ W := by rwa [← V.above, ← V.V.valuation_le_one_iff, ← ha, V.V.valuation_le_one_iff]
    have a0 : a ≠ 0 := fun z => w173738 (z ▸ zero_mem _)
    refine ⟨a⁻¹, (W.mem_or_inv_mem a).resolve_left w173738, inv_ne_zero a0, (V.V.valuation_le_one_iff _).1 ?_⟩
    rw [map_mul, ha, ← map_mul, ← map_mul, inv_mul_cancel₀ a0]
    simp
  choose a w841399 a0 ha using this
  have p0 : ∏ V ∈ fin.toFinset, a V ≠ 0 := Finset.prod_ne_zero_iff.2 fun V _ => a0 V
  have : algebraMap K L (∏ V ∈ fin.toFinset, a V) * x ∈ w163803 W.toSubring f := by
    refine (b _).2 ⟨mul_mem (w422261 _ _ (w394308 trivial)) hx, fun V hV => ?_⟩
    rw [← Finset.prod_erase_mul _ _ (fin.mem_toFinset.2 hV), map_mul, mul_assoc]
    exact mul_mem ((V.above _).2 (prod_mem fun V _ => w841399 V)) (ha V)
  have := mul_mem (w394308 (a := (∏ V ∈ fin.toFinset, a V)⁻¹) (Subring.mem_top _))
    (w095858 le_top subset_rfl (hs.ge this))
  rwa [← mul_assoc, ← map_mul, inv_mul_cancel₀ p0, map_one, one_mul] at this

theorem w759782.v738330 (hd : d ≠ 0) (hC : w714403 d C) (H : w759782 W Q d C f η) : ∃ s : Finset (w289150 K L m),
    (∀ c ∈ s, c.φ = f ∧ c.w115927 W ⊤ ∧ c.w767388 W.toSubring Q ∧ w883243 (c.ring W.toSubring) (η / c.v222264 Q d ^ 16)) ∧
      ∃ β : w289150 K L m → L, (∀ c, β c ∈ w163803 W.toSubring f) ∧ ∑ c ∈ s, β c * c.val c.h = 1 := by
  obtain ⟨ν, t, -⟩ := H.w050328
  let S : Set (w289150 K L m) := {c | c.φ = f ∧ c.w115927 W ⊤ ∧ c.w767388 W.toSubring Q ∧
    w883243 (c.ring W.toSubring) (η / c.v222264 Q d ^ 16)}
  have const : ∀ a ∈ W, algebraMap K L a ∈ w163803 W.toSubring f := fun a ha => w422261 _ _ (w394308 ha)
  have mem : ∀ c ∈ S, c.val c.h ∈ w163803 W.toSubring f := by
    rintro c ⟨rfl, c₁, c₂, -⟩
    exact w510790 c (w422261 _ _ (w551681 rfl)) c₁.1 fun i j => const _ (c₂.coeff i j).2
  let v : w289150 K L m → w163803 W.toSubring f := fun c => if hc : c ∈ S then ⟨_, mem c hc⟩ else 0
  have w573381 : ∀ c ∈ S, (v c : L) = c.val c.h := fun c hc => by simp only [v, dite_eq_left hc]
  have top : Ideal.span (v '' S) = ⊤ := by
    by_contra ne
    obtain ⟨U₀, le, hU₀⟩ := Ideal.image_subset_nonunits_valuationSubring _ ne
    obtain ⟨U, w085426, hU⟩ := w965236 (W := W) U₀ fun a ha => le (const a ha)
    have lt : ∀ c ∈ S, U.valuation (c.val c.h) < 1 := fun c hc =>
      hU _ (U₀.mem_nonunits_iff.1 (hU₀ ⟨v c, Ideal.subset_span ⟨c, hc, rfl⟩, w573381 c hc⟩))
    obtain ⟨c, p, c₁, hp, c₂, c₃⟩ := h.w278090 K L W hW f m Q ν t d C hd hC 16 η H.v371670
    have := lt c ⟨c₁, c₃⟩
    rw [c₂, w289150.val, aevalAeval_C, c₁] at this
    obtain ⟨a, w841399, ha⟩ := v263823 (W := W) U hp (fun i => by simpa [c₂] using (c₃.2.1.coeff 0 i).2) this
    obtain ⟨c, c₁, c₂, c₃⟩ := (h.w961102 K L W hW f m Q ν t d C hd hC).2.2 16 η H.v371670 U w085426
      (fun c => ha.not_ge (c.2 a)) (by
        simpa using add_mem ((U.valuation_le_one_iff _).1 ha.le) ((w085426 a).2 w841399))
    have hc : c ∈ S := ⟨c₁, ⟨c₂.1, c₂.2.1, fun _ _ => trivial⟩, c₃⟩
    exact (lt c hc).ne (v093008 c₃.1.ne ((U.valuation_le_one_iff _).1 (lt c hc).le)
      (c₂.2.2 (w551681 (by simp))))
  obtain ⟨s, hs, β, hβ⟩ := (Submodule.mem_span_image_iff_exists_fun _).1 ((Ideal.eq_top_iff_one _).1 top)
  refine ⟨s, fun c hc => hs hc, fun c => if hc : c ∈ s then β ⟨c, hc⟩ else 0, fun c => ?_, ?_⟩
  · dsimp only
    split_ifs
    exacts [Subtype.prop _, zero_mem _]
  · have := congrArg (Subring.subtype _) hβ
    rw [map_sum, map_one] at this
    rw [← this, ← Finset.sum_coe_sort]
    exact Finset.sum_congr rfl fun c _ => by simp [w573381 c (hs c.2)]

theorem v757872 (tr : Transcendental K f) (he : ∀ i, e i ∈ w163803 W.toSubring f)
    (hi : LinearIndependent (ResidueField W) fun i (V : w037300 W f) => V.1.v040221 (e i)) :
    ∃ (γ : Fin n → L) (p : Fin n → Fin n → K[X]) (i : Fin n → ℕ), (∀ a, γ a ∈ w163803 W.toSubring f) ∧
    (∀ a a', w388255 f (e a * γ a') (p a a')) ∧
      w883243 W.toSubring (Matrix.of fun a a' => (p a a').coeff (i a')).det := by
  obtain ⟨-, -, -, -, b, T, -⟩ := h.closure K L W hW f tr
  choose p hp w518100 using fun (a : Fin n) (γ : w163803 W.toSubring f) => T _ (mul_mem (he a) γ.2)
  let w : w163803 W.toSubring f × ℕ → Fin n → W := fun x a => ⟨(p a x.1).coeff x.2, w518100 _ _ _⟩
  obtain ⟨σ, hσ⟩ := w724149 (fun x a => residue W (w x a)) fun c hc => by
    choose c' hc' using fun a => residue_surjective (c a)
    have small := (h.frame K L W hW f tr).2.1 (∑ a, algebraMap K L (c' a) * e a)
      (sum_mem fun a _ => mul_mem (w422261 _ _ (w394308 (c' a).2)) (he a)) fun β hβ q i hq => by
        have : q = ∑ a, (c' a : K) • p a ⟨β, hβ⟩ := by
          refine transcendental_iff_injective.1 tr ?_
          rw [← hq, map_sum, Finset.sum_mul, map_sum, IntermediateField.coe_sum]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [map_smul, ← hp, mul_assoc, ← Algebra.smul_def, LinearMap.map_smul_of_tower]
          rfl
        have z := hc (⟨β, hβ⟩, i)
        simp only [← hc', ← map_mul, ← map_sum] at z
        rw [residue_eq_zero_iff, W.valuation_lt_one_iff] at z
        simpa [this, w] using z
    refine funext (Fintype.linearIndependent_iff.1 hi c (funext fun V => ?_))
    have w951878 := fun a => ((b _).1 (he a)).2 V.1 V.2
    have := (V.1.w149667 ((V.1.V.valuation_le_one_iff _).1 (small V.1 V.2).le)).2 (small V.1 V.2)
    have e' : ∑ a, algebraMap K L (c' a) * e a = (∑ a, V.1.v926054 (c' a) * ⟨e a, w951878 a⟩ : V.1.V) := by
      rw [AddSubmonoidClass.coe_finsetSum]; rfl
    rw [e', V.1.w932263, map_sum] at this
    rw [Finset.sum_apply]
    refine (Finset.sum_congr rfl fun a _ => ?_).trans this
    rw [Pi.smul_apply, Algebra.smul_def, map_mul, ← hc', V.1.w201312 (w951878 a)]
    rfl
  refine ⟨fun a => (σ a).1, fun a a' => p a (σ a').1, fun a => (σ a).2, fun a => (σ a).1.2, fun a a' => hp _ _, ?_⟩
  let M : Matrix (Fin n) (Fin n) W := .of fun a a' => w (σ a') a
  have u : IsUnit M.det := by
    rw [← residue_ne_zero_iff_isUnit, RingHom.map_det]; exact hσ
  have e' : (Matrix.of fun a a' => (p a (σ a').1).coeff (σ a').2).det = (M.det : K) := (W.subtype.map_det M).symm
  have v := (W.valuation_eq_one_iff _).1 u
  rw [e']
  exact ⟨fun z => by simp [z] at v, M.det.2, (W.valuation_le_one_iff _).1 (by rw [map_inv₀, v, inv_one])⟩

end w439130.v240138.w749911
