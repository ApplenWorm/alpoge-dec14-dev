import P.M54791
import P.M67008

set_option autoImplicit false
set_option pp.maxSteps 30
noncomputable section
namespace w581521.w476154.w101995
open w581521.w527224.w408519 Filter Topology
variable {p : ℕ} [hp : Fact p.Prime]

theorem w899188 (u : w245920.w938593 p) : @IsClosed (w854751 u) _ (u.K : Set ℂ) := isSeqClosed_iff_isClosed.1 fun x a hx t => by
  obtain ⟨b, w747348, w583709⟩ := u.w619158 x (((cauchySeq_iff_tendsto_dist_atTop_0.1 t.cauchySeq).comp
    (((tendsto_add_atTop_nat 1).prod_atTop tendsto_id).comp tendsto_atTop_diagonal)).congr fun i => dist_eq_norm (x (i + 1)) (x i))
  have e : a = b := tendsto_nhds_unique t ((tendsto_iff_norm_sub_tendsto_zero (E := w854751 u)).2 w747348)
  rw [e]
  exact w583709 hx
theorem w472487 {C : Type} [NormedField C] [IsUltrametricDist C] [IsAlgClosed C] {K : Subfield C}
    (res : ∀ a : C, ‖a‖ ≤ 1 → ∃ b ∈ K, ‖a - b‖ < 1) {a : C} (a1 : ‖a‖ ≤ 1) : ∃ b ∈ K, ‖b‖ ≤ 1 ∧ ‖a - b ^ p‖ < 1 := by
  obtain ⟨t, rfl⟩ := IsAlgClosed.exists_pow_nat_eq a hp.1.pos
  have t1 : ‖t‖ ≤ 1 := (pow_le_one_iff_of_nonneg (norm_nonneg _) hp.1.ne_zero).1 ((norm_pow t p).symm.trans_le a1)
  obtain ⟨b, w277002, w747348⟩ := res t t1
  have w583709 : ‖b‖ ≤ 1 := by rw [← sub_sub_cancel t b]; exact v796781 t1 w747348.le
  refine ⟨b, w277002, w583709, lt_of_le_of_lt ?_ w747348⟩
  simpa using v038025 (Finset.range p) (fun _ => t) (norm_nonneg _) w583709 fun _ => ⟨t1, le_rfl⟩
theorem w244317 (u : w245920.w938593 p) (a : u.W) : ∃ b, (p : u.W) ∣ a - b ^ p := by
  obtain ⟨a0, a1⟩ := (u.hW a).1 a.2
  obtain ⟨b, w277002, w747348, w583709⟩ : ∃ b ∈ u.K, u.v.ν b ≤ 1 ∧ u.v.ν (a - b ^ p) < 1 := w472487 (C := w854751 u) u.w420516.2 a1
  have m := sub_mem a0 (pow_mem w277002 p)
  have p0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hp.1.ne_zero
  refine ⟨⟨b, (u.hW b).2 ⟨w277002, w747348⟩⟩, ⟨_, (u.hW _).2 ⟨div_mem m (natCast_mem u.K p), ?_⟩⟩, Subtype.ext (mul_div_cancel₀ _ p0).symm⟩
  rw [map_div₀, div_le_one (u.v.ν.pos p0), u.v.hp.2]
  exact u.w420516.1 _ m w583709
theorem w614498 {u : w245920.w938593 p} {e : PowerSeries u.W →+* ℂ} {t : ℕ → ℂ} {σ : w245920.w509195} (h : σ ∈ w517287 u e t) (c : w245920.w855840 (p := p) σ 1) :
    ∀ a ∈ (e.range ∪ Set.range t ∪ {ζ | ∃ j, ζ ^ p ^ j = 1} : Set ℂ), σ a = a := by
  rintro a ((⟨f, rfl⟩ | ⟨j, rfl⟩) | ⟨j, z⟩)
  exacts [h.1 f, h.2 j, (c j a z).trans (w835430 j a z).symm]

theorem w952731 : w973852 := fun p hp u e t O _ w754461 w022064 u' s b r w500014 ht r1 st h hG hχ mv => by
  obtain ⟨y, w253539, w223984, y2⟩ := v709014 (C := w854751 u') hp.1 (w891295 u') (w244317 u) e t w022064.1 w022064.2 s u'.K (w899188 u')
    (fun a ha x => (u'.w420516.1 a ha x).trans_eq u'.v.hp.2.symm) (fun f => ⟨(u'.hW _).1 (w500014 f).1, (w500014 f).2⟩) ht w754461.alg b r1 h
    (w614498 hG hχ) (fun a ha => ⟨st h hG a ha, st h.symm ⟨fun f => h.symm_apply_eq.2 (hG.1 f).symm,
      fun j => h.symm_apply_eq.2 (hG.2 j).symm⟩ a ha⟩) mv
  exact ⟨y, (w754461.int y).2 w223984, fun σ a c d => (Subfield.closure_le (t := RingHom.eqLocusField (σ : ℂ →+* ℂ) (RingHom.id ℂ))).2
    (fun z hz => hz.elim (w614498 a c z) (d z)) w253539, y2⟩
theorem w757348 : w264408 := fun _ _ _ => w952731

end w581521.w476154.w101995
