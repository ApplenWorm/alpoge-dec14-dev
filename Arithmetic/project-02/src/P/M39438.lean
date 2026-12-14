import P.M25083

noncomputable section

namespace w439130.w618655.w445758

open MvPolynomial V.w052580 w824234 Encodable

@[reducible] def w062698 (x : ℕ → ℂ) (t : ℂ) : Prop := Transcendental (IntermediateField.adjoin ℚ (Set.range x)) t

theorem v939105 (C : w173926) (p q : v107705) (u : ℕ → ℂ) : (p.mul q).val u = p.val u * q.val u := by
  have h1 := (C (p.mul q) q).2.2.2.2.2.1 ℂ u
  have h2 := (C p q).2.2.1
  have h3 := (C p q).2.2.2.2.2.1 ℂ u
  have h4 := (C q p).2.2.2.2.2.1 ℂ u
  rw [h1, h2, map_mul, ← h3, ← h4]

def w566154 (l : List v107705) : v107705 := l.foldr v107705.mul [(false, [])]

theorem w427006 (C : w173926) (l : List v107705) (u : ℕ → ℂ) :
    (w566154 l).val u = (l.map fun p => p.val u).prod := by
  induction l with
  | nil => simp [w566154, v107705.val]
  | cons p l ih =>
    rw [List.map_cons, List.prod_cons, ← ih]
    exact v939105 C p _ u

theorem w603768 (C : w173926) {u u' : ℕ → ℂ} (h : w694117 u u') (p : v107705) : p.val u = 0 ↔ p.val u' = 0 := by
  rw [(C p p).2.2.2.2.2.1 ℂ u, (C p p).2.2.2.2.2.1 ℂ u']
  exact h _

theorem w740845 (w177507 : w799279) {p : v107705} {x : ℕ → ℂ} {t : ℂ} (ht : w062698 x t)
    (hp : ∃ t', p.val (v189870 t' x) ≠ 0) : p.val (v189870 t x) ≠ 0 :=
  fun h => ht ((w177507.relation x t).2 ⟨p, h, hp⟩)

theorem transfer (w177507 : w799279) (C : w173926) {x x' : ℕ → ℂ} (hs : w694117 x x') {p : v107705}
    (hp : ∃ t, p.val (v189870 t x) ≠ 0) : ∃ t, p.val (v189870 t x') ≠ 0 := by
  obtain ⟨t, -, ht⟩ := w177507.avoid ℕ x ∅ Set.countable_empty
  obtain ⟨t', -, ht'⟩ := w177507.avoid ℕ x' ∅ Set.countable_empty
  exact ⟨t', fun h => w740845 w177507 ht hp ((w603768 C (w177507.free x x' t t' hs ht ht') p).2 h)⟩

theorem v537254 (T : v483322) (w177507 : w799279) (hK : v706319) (G : List v107705) (x : ℕ → ℂ) (t₁ : ℂ)
    (ht₁ : w062698 x t₁) (hG : ¬v922859 G (v189870 t₁ x)) :
    ∃ p : v107705, (∃ t, p.val (v189870 t x) ≠ 0) ∧ ∀ t, v922859 G (v189870 t x) → p.val (v189870 t x) = 0 := by
  classical
  by_contra hno
  push Not at hno
  have C := T.code
  obtain ⟨w065886, -, w512847⟩ := (v665726 T (w727303 T (c := fun q : v107705 => q) Computable.id)).1
  obtain ⟨w995170, -, w449987⟩ := (v665726 T (w727303 T (c := fun q : v107705 => q) Computable.id)).2
  obtain ⟨w328453, -, w003307⟩ := (v665726 T (w719949 T (c := fun q : v107705 => q) Computable.id)).2
  let nz : v107705 → Prop := fun p => ∃ t, p.val (v189870 t x) ≠ 0
  let F : v107705 ⊕ v107705 ⊕ Unit → List v107705 := Sum.elim (fun q => if q.val x = 0 then w065886 q else w995170 q)
    (Sum.elim (fun p => if nz p then w328453 p else []) fun _ => G)
  let E' : ℕ → List v107705 := fun i => (decode (α := v107705 ⊕ v107705 ⊕ Unit) i).elim [] F
  have w745764 : ∀ s, E' (encode s) = F s := fun s => by
    show Option.elim (decode (α := v107705 ⊕ v107705 ⊕ Unit) (encode s)) [] F = F s
    rw [encodek]
    rfl
  have triv : ∀ u, v922859 [] u := fun u => ⟨u, by simp⟩
  have w596599 : ∀ N, ∃ u, ∀ i ≤ N, v922859 (E' i) u := by
    intro N
    let Ps : List v107705 := ((List.range (N + 1)).filterMap fun i =>
      (decode (α := v107705 ⊕ v107705 ⊕ Unit) i).bind fun s => s.elim (fun _ => none) (Sum.elim some fun _ => none)).filter
        fun p => decide (nz p)
    have hPs : ∀ p ∈ Ps, nz p := fun p hp => of_decide_eq_true (List.mem_filter.1 hp).2
    obtain ⟨t₀, -, ht₀⟩ := w177507.avoid ℕ x ∅ Set.countable_empty
    have hnz : nz (w566154 Ps) := ⟨t₀, by
      rw [w427006 C]
      refine List.prod_ne_zero fun h0 => ?_
      obtain ⟨p, hp, hp0⟩ := List.mem_map.1 h0
      exact w740845 w177507 ht₀ (hPs p hp) hp0⟩
    obtain ⟨t, w112793, w462405⟩ := hno _ hnz
    rw [w427006 C] at w462405
    refine ⟨v189870 t x, fun i hi => ?_⟩
    cases hd : decode (α := v107705 ⊕ v107705 ⊕ Unit) i with
    | none =>
      have e : E' i = [] := by
        show Option.elim (decode (α := v107705 ⊕ v107705 ⊕ Unit) i) [] F = _
        rw [hd]
        rfl
      rw [e]
      exact triv _
    | some s =>
      have e : E' i = F s := by
        show Option.elim (decode (α := v107705 ⊕ v107705 ⊕ Unit) i) [] F = _
        rw [hd]
        rfl
      rw [e]
      rcases s with q | p | _
      · by_cases hq : q.val x = 0
        · show v922859 (if q.val x = 0 then w065886 q else w995170 q) _
          rw [ite_eq_left hq]
          exact (w512847 q _).1 hq
        · show v922859 (if q.val x = 0 then w065886 q else w995170 q) _
          rw [ite_eq_right hq]
          exact (w449987 q _).1 hq
      · by_cases hp : nz p
        · show v922859 (if nz p then w328453 p else []) _
          rw [ite_eq_left hp]
          refine (w003307 p _).1 fun h0 => w462405 (List.prod_eq_zero (List.mem_map.2 ⟨p, ?_, h0⟩))
          exact List.mem_filter.2 ⟨List.mem_filterMap.2 ⟨i, List.mem_range.2 (Nat.lt_succ_of_le hi),
            by rw [hd]; rfl⟩, decide_eq_true hp⟩
        · show v922859 (if nz p then w328453 p else []) _
          rw [ite_eq_right hp]
          exact triv _
      · exact w112793
  obtain ⟨u, hu⟩ := hK E' w596599
  have w789555 : w694117 x fun i => u (i + 1) := by
    intro P
    obtain ⟨r, hr, -⟩ := (C [] []).2.2.2.2.2.2 P
    have e1 : aeval x P = r.val x := by rw [← hr, (C r r).2.2.2.2.2.1 ℂ x]
    have e2 : aeval (fun i => u (i + 1)) P = r.val fun i => u (i + 1) := by
      rw [← hr, (C r r).2.2.2.2.2.1 ℂ (fun i => u (i + 1))]
    rw [e1, e2]
    have hF := hu (encode (Sum.inl r : v107705 ⊕ v107705 ⊕ Unit))
    rw [w745764] at hF
    change v922859 (if r.val x = 0 then w065886 r else w995170 r) u at hF
    by_cases hr0 : r.val x = 0
    · rw [ite_eq_left hr0] at hF
      exact ⟨fun _ => (w512847 r u).2 hF, fun _ => hr0⟩
    · rw [ite_eq_right hr0] at hF
      exact ⟨fun h => absurd h hr0, fun h => absurd h ((w449987 r u).2 hF)⟩
  have ht' : w062698 (fun i => u (i + 1)) (u 0) := by
    intro halg
    obtain ⟨p, hp0, hp⟩ := (w177507.relation _ _).1 halg
    have w744610 : nz p := transfer w177507 C (fun P => (w789555 P).symm) hp
    have hF := hu (encode (Sum.inr (Sum.inl p) : v107705 ⊕ v107705 ⊕ Unit))
    rw [w745764] at hF
    change v922859 (if nz p then w328453 p else []) u at hF
    rw [ite_eq_left w744610] at hF
    rw [w158991] at hp0
    exact (w003307 p u).2 hF hp0
  have w800729 : v922859 G (v189870 (u 0) fun i => u (i + 1)) := by
    rw [w158991]
    have hF := hu (encode (Sum.inr (Sum.inr ()) : v107705 ⊕ v107705 ⊕ Unit))
    rwa [w745764] at hF
  exact hG (w177507.shadow G _ _ (w177507.free _ x _ _ (fun P => (w789555 P).symm) ht' ht₁) w800729)

end w439130.w618655.w445758
