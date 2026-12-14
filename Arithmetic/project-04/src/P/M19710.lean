import P.M61470
import P.M82783
set_option autoImplicit false
namespace w258468.w949994.C
open Set w803620 w258468.C
open w740347.w196953.J (w707046)

theorem w988774 (w706332 : w803620.w015025) (fin : w803620.w383877) (w676138 : w803620.w846000) (rel : w803620.w243048) : w258468.C.w605964 := by
  intro k K _ _ _ _ w569592 σ _ _ z D w357546
  classical
  have mem : ∀ μ m g, g ∈ w608293 D μ m ↔ w141995 D μ m (fun _ => 1) g := fun μ m g => by
    obtain ⟨U, hU⟩ := (w706332 k K w569592 σ z D w357546 μ m fun _ => 1).1
    exact ⟨fun h => (hU g).1 (Submodule.span_le.2 (fun a p => (hU a).2 p) h), fun h => Submodule.subset_span h⟩
  refine ⟨fun μ m => ⟨mem μ m, fun ⟨T, hT⟩ => ?_, fun p g h O o π u => ?_, fun p n a => ⟨p, v343061 w357546.tb n a⟩⟩, fun ι _ b w w579066 => ⟨?_, fun h i => (mem _ _ _).2 fun O o => ?_⟩,
    fun F τ _ _ _ _ _ _ y D' f => ?_⟩
  · obtain ⟨δ, δ0, c, n, ν, h⟩ := fin k K w569592 σ z D w357546 _ fun i => (T.equivFin.symm i : K)
    refine v704198 (((Submodule.fg_span ((finite_range z).insert 1)).pow _).mul (Submodule.fg_span (finite_range ν))) (pow_ne_zero _ δ0) fun g p => h m m g fun O o => ?_
    exact (((w706332 k K w569592 σ z D w357546 μ m fun _ => 1).2.2 g ((mem _ _ _).1 p)).2.2 _ (fun i => (T.equivFin.symm i : K))
      (fun O o q => hT O o fun t a => by simpa using q (T.equivFin ⟨t, a⟩)) O o).mono (one_mul _).le
  · obtain ⟨d, e⟩ := Nat.exists_eq_add_of_le (ex m (p O))
    rw [e, pow_add, ← mul_assoc, mul_comm]
    exact ((mem _ _ _).1 h O o π u).smul (by rw [mul_one, map_pow]; exact pow_le_one' u.2.1.le d)
  · refine ⟨((finite_range z).union (finite_range b)).toFinset, fun O _ h => max_eq_left (Nat.sInf_le ⟨one_pos, fun i π _ => ⟨z, fun j => h _ (by simp), ?_⟩⟩)⟩
    rw [ceilDiv_one, Nat.sub_self, pow_zero, mul_one, w707046, show (Matrix.of fun a c => D a (z c)) = 1 from Matrix.ext fun a c => (w357546.dual a c).trans Matrix.one_apply.symm,
      Matrix.det_one, map_one, one_pow, mul_one]
    exact (O.valuation_le_one_iff _).2 (h _ (by simp))
  · have q := Nat.sInf_mem (s := {r | 0 < r ∧ ∀ i, w258468.P.w056814 D (fun _ => r) O w (b i) 1}) ⟨w, w579066, fun i => h i O o⟩
    rw [w841755, max_eq_right q.1]
    exact q.2 i
  · obtain ⟨z', e, tb, rfl, h⟩ := ext w357546.tb f.tb
    obtain ⟨⟨E, w864189, -⟩, r⟩ := w676138 k K w569592 σ z' tb
    obtain ⟨w847787, w513829⟩ := r z D w357546
    exact ⟨(w707046 D z')⁻¹, inv_ne_zero w847787, fun O o m g γ => ((rel k F K σ τ z' E D' e w864189 f h).2 O o m _ γ).symm.trans
      (exists_congr fun u => and_congr_right fun _ => by rw [w513829 E w864189 u]; exact v081207 O w847787 g _ γ m)⟩

end w258468.w949994.C
