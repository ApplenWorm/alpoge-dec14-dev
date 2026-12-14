import P.M72197

namespace w439130.w705092.v256363
open w439130.w705092.Order

theorem w386964 : w399291 := by
  intro hW hC w436837 d V _ _ ε φ col hφ hb
  have w519863 : ∀ v g, v380217 ε v (φ g) = v380217 ε v g := fun v g => (hφ.2 v g).1
  have hmul : ∀ v g h, v809484 ε v (g * h) = v809484 ε v g * v809484 ε (v380217 ε v g) h :=
    fun v g h => (((hW d V ε v).2.2.2.2 g).1 h).2
  have w313712 : ∀ v, v809484 ε v 1 = 1 := fun v => (hW d V ε v).2.2.1
  have hgen : ∀ i v, v809484 ε v (φ (gen i)) = v809484 ε v (gen i) := by
    intro i v
    have hmem : gen i ∈ v121055 (v108763 col i) := Subgroup.subset_closure ⟨i, by simp [v108763], rfl⟩
    have hnot : ¬w932892 ε (v108763 col i) v (gen i) := fun hoff =>
      ((w436837 d V ε (v108763 col i) v).2 (gen i) hmem hoff).1 ((hb i).2 v)
    simp only [w932892, not_forall, not_not] at hnot
    obtain ⟨n, hn⟩ := hnot
    have key := ((((hC d V ε).2.1 φ ε hφ).2.2 v (gen i)).1 (v394181 (v108763 col i) ^ n)).mpr hn
    rw [key, map_zpow, (hb i).1, hn]
  intro v g
  have hg : g ∈ Subgroup.closure (Set.range (gen (d := d + 2))) := by
    rw [show Set.range (gen (d := d + 2)) = Set.range PresentedGroup.of from rfl,
      PresentedGroup.closure_range_of]
    exact Subgroup.mem_top g
  revert v
  induction hg using Subgroup.closure_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    exact hgen i
  | one => intro v; rw [map_one]
  | mul a b _ _ ha hb' =>
    intro v
    rw [map_mul, hmul, hmul, ha, w519863, hb']
  | inv a _ ha =>
    intro v
    have e1 : v809484 ε v (φ a⁻¹) * v809484 ε (v380217 ε v a⁻¹) a = 1 := by
      rw [← ha, ← w519863 v a⁻¹, ← hmul, ← map_mul, inv_mul_cancel, map_one, w313712]
    have e2 : v809484 ε v a⁻¹ * v809484 ε (v380217 ε v a⁻¹) a = 1 := by
      rw [← hmul, inv_mul_cancel, w313712]
    rw [eq_inv_of_mul_eq_one_left e1, eq_inv_of_mul_eq_one_left e2]

end w439130.w705092.v256363
