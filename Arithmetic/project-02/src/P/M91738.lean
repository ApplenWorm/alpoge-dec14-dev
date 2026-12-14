import P.M33554
noncomputable section
namespace w439130.w618655
namespace w013841
open MvPolynomial V.w052580 w824234 Encodable

theorem w820787 {R S F : Type} [CommRing R] [CommRing S] [FunLike F R S] [RingHomClass F R S] (f : F)
    (v : ℕ → R) (c : v107705) : c.val (fun i => f (v i)) = f (c.val v) := by
  unfold v107705.val
  rw [map_list_sum, List.map_map]
  congr 1
  apply List.map_congr_left
  intro m _
  simp only [Function.comp_apply, map_mul, map_list_prod, List.map_map]
  split_ifs <;> simp [Function.comp_def]

theorem w748205 {R : Type} [CommRing R] (v : ℕ → R) (c : v107705) :
    c.val v = aeval v (c.val (X : ℕ → MvPolynomial ℕ ℤ)) := by
  rw [← w820787 (aeval (R := ℤ) v)]; simp only [aeval_X]

def w263080 (c : v107705) : v107705 := c.map fun m => (m.1, m.2.map (2 * ·))

def nz (c : v107705) : v107705 := ((w263080 c).map fun m => (m.1, 1 :: m.2)) ++ [(true, [])]

def w566154 (l : List v107705) : v107705 := l.foldr v107705.mul [(false, [])]

theorem w924156 {R : Type} [CommRing R] (c : v107705) (v : ℕ → R) : (w263080 c).val v = c.val fun j => v (2 * j) := by
  simp [w263080, v107705.val, List.map_map, Function.comp_def]

theorem w254808 {R : Type} [CommRing R] (c : v107705) (v : ℕ → R) : (nz c).val v = v 1 * (w263080 c).val v - 1 := by
  simp only [nz, v107705.val, List.map_append, List.sum_append, List.map_map, Function.comp_def, List.map_cons,
    List.prod_cons, List.map_nil, List.sum_cons, List.sum_nil, List.prod_nil]
  rw [← List.sum_map_mul_left]
  simp only [mul_left_comm (v 1)]
  simp [sub_eq_add_neg]

theorem w610320 (x y : ℕ → ℂ) (j : ℕ) : w392675 x y (2 * j) = x j := by simp [w392675]

theorem w231015 (x y : ℕ → ℂ) : w392675 x y 1 = y 0 := by simp [w392675]

theorem w846593 (h : w173926) (l : List v107705) (x : ℕ → ℂ) :
    (w566154 l).val x = (l.map fun c => c.val x).prod := by
  induction l with
  | nil => simp [w566154, v107705.val]
  | cons c l ih =>
    simp only [w566154, List.foldr_cons, List.map_cons, List.prod_cons] at ih ⊢
    rw [w748205, (h c _).2.2.1, map_mul, ← w748205, ← w748205, ih]

open scoped Classical in
def w722740 (E : List v107705) (x : ℕ → ℂ) : ℕ → List v107705
  | 0 => E
  | n + 1 => match (decode n : Option v107705) with
    | none => []
    | some c => if c.val x = 0 then [w263080 c] else [nz c]

theorem w459950 (c : v107705) (x : ℕ → ℂ) : v922859 [w263080 c] x ↔ c.val x = 0 := by
  simp only [v922859, List.mem_singleton, forall_eq, w924156, w610320, exists_const]

theorem w623768 (c : v107705) (x : ℕ → ℂ) : v922859 [nz c] x ↔ c.val x ≠ 0 := by
  simp only [v922859, List.mem_singleton, forall_eq, w254808, w924156, w610320, w231015]
  constructor
  · rintro ⟨y, hy⟩ h0
    rw [h0, mul_zero, zero_sub] at hy
    exact one_ne_zero (neg_eq_zero.mp hy)
  · intro h0
    exact ⟨fun _ => (c.val x)⁻¹, by simp [h0]⟩

end w013841
open MvPolynomial V.w052580 w824234 Encodable w013841
open scoped Classical

theorem w752112 : w319587 := by
  intro w564485 w344057 w115587 E x hx
  obtain ⟨N, hN⟩ : ∃ N, ¬∃ x', ∀ i ≤ N, v922859 (w722740 E x i) x' := by
    by_contra hc
    obtain ⟨x', hx'⟩ := w115587 (w722740 E x) fun N => by
      by_contra h
      exact hc ⟨N, h⟩
    refine hx (w344057.shadow E x' x (fun p => ?_) (hx' 0))
    obtain ⟨r, hr, -⟩ := (w564485.code [] []).2.2.2.2.2.2 p
    have key := hx' (encode r + 1)
    simp only [w722740, encodek] at key
    rw [← hr, ← w748205, ← w748205]
    split_ifs at key with h0
    · exact ⟨fun _ => h0, fun _ => (w459950 r x').mp key⟩
    · exact ⟨fun h1 => absurd h1 ((w623768 r x').mp key), fun h1 => absurd h1 h0⟩
  let L : List v107705 := (List.range N).filterMap fun n => (decode n : Option v107705)
  refine ⟨L.filter fun c => c.val x = 0, w566154 (L.filter fun c => c.val x ≠ 0), ?_, ?_, ?_⟩
  · intro c hc
    simpa using (List.mem_filter.mp hc).2
  · rw [w846593 w564485.code]
    refine List.prod_ne_zero fun h0 => ?_
    obtain ⟨c, hc, e⟩ := List.mem_map.mp h0
    exact (by simpa using (List.mem_filter.mp hc).2 : c.val x ≠ 0) e
  · intro x' hA hd hE
    refine hN ⟨x', fun i hi => ?_⟩
    cases i with
    | zero => exact hE
    | succ n =>
      simp only [w722740]
      cases w554030 : (decode n : Option v107705) with
      | none => exact ⟨0, by simp⟩
      | some c =>
        have w916902 : c ∈ L := List.mem_filterMap.mpr ⟨n, List.mem_range.mpr (by omega), w554030⟩
        simp only
        split_ifs with h0
        · exact (w459950 c x').mpr (hA c (List.mem_filter.mpr ⟨w916902, by simpa using h0⟩))
        · refine (w623768 c x').mpr fun h1 => hd ?_
          rw [w846593 w564485.code]
          exact List.prod_eq_zero (List.mem_map.mpr ⟨c, List.mem_filter.mpr ⟨w916902, by simpa using h0⟩, h1⟩)

end w439130.w618655
