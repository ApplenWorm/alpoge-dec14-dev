import P.M33554
noncomputable section
namespace w439130.w618655
namespace w386142
open MvPolynomial V.w052580 w824234

def w382937 {R : Type} (x y : ℕ → R) (i : ℕ) : R := if i % 2 = 0 then x (i / 2) else y (i / 2)

theorem w675895 (x y : ℕ → ℂ) : w392675 x y = w382937 x y := rfl

theorem w820787 {R S F : Type} [CommRing R] [CommRing S] [FunLike F R S] [RingHomClass F R S] (f : F)
    (v : ℕ → R) (c : v107705) : c.val (fun i => f (v i)) = f (c.val v) := by
  unfold v107705.val
  rw [map_list_sum, List.map_map]
  congr 1
  apply List.map_congr_left
  intro m _
  simp only [Function.comp_apply, map_mul, map_list_prod, List.map_map]
  split_ifs <;> simp [Function.comp_def]

theorem w186668 {R S : Type} (f : R → S) (x y : ℕ → R) :
    (fun i => f (w382937 x y i)) = w382937 (fun i => f (x i)) (fun i => f (y i)) := by
  funext i; unfold w382937; split_ifs <;> rfl

theorem w282254 {R : Type} [CommRing R] (c : v107705) (u v : ℕ → R) (h : ∀ m ∈ c, ∀ i ∈ m.2, u i = v i) :
    c.val u = c.val v := by
  unfold v107705.val
  congr 1
  apply List.map_congr_left
  intro m hm
  congr 2
  exact List.map_congr_left (h m hm)

def w375114 (E : List v107705) : ℕ := (E.flatMap fun c => c.flatMap fun m => m.2).sum + 1

theorem w724921 (E : List v107705) {c : v107705} (hc : c ∈ E) {m : Bool × List ℕ} (hm : m ∈ c) {i : ℕ}
    (hi : i ∈ m.2) : i < w375114 E := by
  have : i ∈ E.flatMap fun c => c.flatMap fun m => m.2 :=
    List.mem_flatMap.mpr ⟨c, hc, List.mem_flatMap.mpr ⟨m, hm, hi⟩⟩
  exact Nat.lt_succ_of_le (List.le_sum_of_mem this)

theorem w432969 {R : Type} [CommRing R] (E : List v107705) {c : v107705} (hc : c ∈ E) (x y y' : ℕ → R)
    (h : ∀ j < w375114 E, y j = y' j) : c.val (w382937 x y) = c.val (w382937 x y') := by
  refine w282254 c _ _ fun m hm i hi => ?_
  unfold w382937
  split_ifs
  · rfl
  · exact h _ (lt_of_le_of_lt (Nat.div_le_self _ _) (w724921 E hc hm hi))

theorem w748205 {R : Type} [CommRing R] (v : ℕ → R) (c : v107705) :
    c.val v = aeval v (c.val (X : ℕ → MvPolynomial ℕ ℤ)) := by
  rw [← w820787 (aeval (R := ℤ) v)]; simp only [aeval_X]

theorem w542386 (r : MvPolynomial ℕ ℚ) : ∃ n : ℕ, n ≠ 0 ∧ ∃ R : MvPolynomial ℕ ℤ,
    ∀ v : ℕ → ℂ, (n : ℂ) * aeval v r = aeval v R := by
  induction r using MvPolynomial.induction_on with
  | C a =>
    refine ⟨a.den, a.den_nz, C a.num, fun v => ?_⟩
    have e : (a : ℂ) = a.num / a.den := Rat.cast_def a
    have hd : (a.den : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr a.den_nz
    simp only [aeval_C, map_intCast, eq_intCast]
    rw [show algebraMap ℚ ℂ a = (a : ℂ) from rfl, e]
    field_simp
  | add p q hp hq =>
    obtain ⟨n₁, h₁, R₁, e₁⟩ := hp
    obtain ⟨n₂, h₂, R₂, e₂⟩ := hq
    refine ⟨n₁ * n₂, mul_ne_zero h₁ h₂, (n₂ : MvPolynomial ℕ ℤ) * R₁ + (n₁ : MvPolynomial ℕ ℤ) * R₂, fun v => ?_⟩
    simp only [map_add, map_mul, map_natCast, ← e₁ v, ← e₂ v]
    push_cast
    ring
  | mul_X p i hp =>
    obtain ⟨n, h, R, e⟩ := hp
    exact ⟨n, h, R * X i, fun v => by simp only [map_mul, aeval_X, ← e v]; ring⟩

theorem w348245 (x : ℕ → ℂ) (z : ℂ) (hz : z ∈ IntermediateField.adjoin ℚ (Set.range x)) :
    ∃ P Q : MvPolynomial ℕ ℤ, aeval x Q ≠ 0 ∧ z * aeval x Q = aeval x P := by
  obtain ⟨r, s, rfl⟩ := (IntermediateField.mem_adjoin_range_iff ℚ x z).mp hz
  by_cases hs : aeval x s = 0
  · exact ⟨0, 1, by simp, by simp [hs]⟩
  obtain ⟨n, hn, R, w316332⟩ := w542386 r
  obtain ⟨m, hm, S, w459056⟩ := w542386 s
  have hn' : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  have hm' : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm
  refine ⟨(m : MvPolynomial ℕ ℤ) * R, (n : MvPolynomial ℕ ℤ) * S, ?_, ?_⟩
  · simp only [map_mul, map_natCast, ← w459056]
    exact mul_ne_zero hn' (mul_ne_zero hm' hs)
  · simp only [map_mul, map_natCast, ← w316332, ← w459056]
    field_simp

theorem w816503 (x : ℕ → ℂ) (l : List ℂ) (hl : ∀ z ∈ l, z ∈ IntermediateField.adjoin ℚ (Set.range x)) :
    ∃ D : MvPolynomial ℕ ℤ, aeval x D ≠ 0 ∧ ∀ z ∈ l, ∃ P : MvPolynomial ℕ ℤ, z * aeval x D = aeval x P := by
  induction l with
  | nil => exact ⟨1, by simp, by simp⟩
  | cons z l ih =>
    obtain ⟨D, hD, hP⟩ := ih fun w hw => hl w (List.mem_cons_of_mem _ hw)
    obtain ⟨P, Q, hQ, e⟩ := w348245 x z (hl z (by simp))
    refine ⟨Q * D, by simp [hQ, hD], fun w hw => ?_⟩
    rcases List.mem_cons.mp hw with rfl | hw
    · exact ⟨P * D, by simp only [map_mul]; rw [← mul_assoc, e]⟩
    · obtain ⟨P', e'⟩ := hP w hw
      exact ⟨Q * P', by simp only [map_mul]; rw [mul_left_comm, e']⟩

theorem w124476 {ι R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (a : ι → R) (p : MvPolynomial ι ℤ) :
    f (aeval a p) = aeval (fun i => f (a i)) p := by
  induction p using MvPolynomial.induction_on with
  | C n => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp => simp only [map_mul, hp, aeval_X]

def v877436 (h : w173926) (f : MvPolynomial ℕ ℤ) : v107705 := Classical.choose ((h [] []).2.2.2.2.2.2 f)

theorem w296057 (h : w173926) (f : MvPolynomial ℕ ℤ) {R : Type} [CommRing R] (v : ℕ → R) :
    (v877436 h f).val v = aeval v f := by
  have hs : (v877436 h f).val (X : ℕ → MvPolynomial ℕ ℤ) = f := (Classical.choose_spec ((h [] []).2.2.2.2.2.2 f)).1
  rw [w748205, hs]

theorem v688272 (n : ℕ) (f : ℕ → ℂ) : ((List.range n).map f).sum = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => simp
  | succ n ih => simp [List.range_succ, Finset.sum_range_succ, ih]

theorem w610320 (x y : ℕ → ℂ) (j : ℕ) : w392675 x y (2 * j) = x j := by simp [w392675]

theorem w329752 (x y : ℕ → ℂ) (j : ℕ) : w392675 x y (2 * j + 1) = y j := by
  have h1 : (2 * j + 1) % 2 = 1 := by omega
  simp only [w392675, h1, one_ne_zero, ite_false]
  congr 1
  omega

end w386142
end w439130.w618655
