import P.M33554
noncomputable section
namespace w439130.w618655
namespace w132453
open MvPolynomial V.w052580 w824234 Encodable

theorem w610320 (x z : ℕ → ℂ) (k : ℕ) : w392675 x z (2 * k) = x k := by
  have h : 2 * k % 2 = 0 := by omega
  unfold w392675; simp only [h, ite_true]; congr 1; omega

theorem w329752 (x z : ℕ → ℂ) (k : ℕ) : w392675 x z (2 * k + 1) = z k := by
  have h : ¬(2 * k + 1) % 2 = 0 := by omega
  unfold w392675; simp only [h, ite_false]; congr 1; omega

theorem w874091 (w : ℕ → ℂ) (j : ℕ) : w392675 (fun i => w (2 * i)) (fun i => w (2 * i + 1)) j = w j := by
  by_cases h : j % 2 = 0
  · unfold w392675; simp only [h, ite_true]; congr 1; omega
  · unfold w392675; simp only [h, ite_false]; congr 1; omega

theorem w650567 {α : Type} [Primcodable α] {R S : α → (ℕ → ℂ) → Prop} (h : v750849 R)
    (e : ∀ a x, S a x ↔ R a x) : v750849 S := by
  obtain ⟨E, hE, h⟩ := h
  exact ⟨E, hE, fun a x => (e a x).trans (h a x)⟩

theorem w967286 : v750849 fun (E : List v107705) x => v922859 E x :=
  ⟨fun E => E, Computable.id, fun _ _ => Iff.rfl⟩

theorem w674614 (C : v794786) :
    ∃ N : List v107705 → List v107705, Computable N ∧ ∀ E x, ¬v922859 E x ↔ v922859 (N E) x := by
  obtain ⟨N, hN, h⟩ := C (List v107705) (fun E x => v922859 E x) w967286
  exact ⟨N, hN, h⟩

theorem w499136 (T : v483322) : ∃ Z : v107705 → List v107705, Computable Z ∧
    ∀ c x, aeval x (v107705.val (X : ℕ → MvPolynomial ℕ ℤ) c) = 0 ↔ v922859 (Z c) x := by
  obtain ⟨Z, w512847, h⟩ := (T.w773799.zero (p := fun c : v107705 => v107705.val (X : ℕ → MvPolynomial ℕ ℤ) c)
    ⟨fun c => c, Computable.id, fun _ => rfl⟩).1
  exact ⟨Z, w512847, h⟩

def w070151 (L : List (List v107705)) (x : ℕ → ℂ) : Prop :=
  ∀ k ∈ List.range L.length, v922859 (L.getD k []) fun i => x (Nat.pair k i)

theorem w274037 (T : v483322) :
    ∃ A : List (List v107705) → List v107705, Computable A ∧ ∀ L x, w070151 L x ↔ v922859 (A L) x := by
  have h1 := T.w773799.comp (α := List (List v107705) × ℕ) (β := List v107705) (R := fun E x => v922859 E x)
    (f := fun p => p.1.getD p.2 []) (v := fun q => Nat.pair q.1.2 q.2) w967286
    ((Primrec.list_getD []).to_comp.comp Computable.fst Computable.snd)
    (Primrec₂.natPair.to_comp.comp (Computable.snd.comp Computable.fst) Computable.snd)
  obtain ⟨A, hA, h⟩ := T.w773799.all (l := fun L : List (List v107705) => List.range L.length) h1
    (Primrec.list_range.comp Primrec.list_length).to_comp
  exact ⟨A, hA, fun L x => h L x⟩

abbrev w348541 : Type := List v107705 × List (Option (Bool × ℕ))

def w691205 (s : List (Option (Bool × ℕ))) (i : ℕ) : ℕ :=
  (s.getD i none).elim 1 fun t => bif t.1 then 2 * t.2 + 3 else 2 * t.2

def w116058 (s : List (Option (Bool × ℕ))) (x z : ℕ → ℂ) (i : ℕ) : ℂ :=
  (s.getD i none).elim 0 fun t => bif t.1 then z t.2 else x t.2

def w656764 (a : w348541) (x : ℕ → ℂ) : Prop := ∃ z, v922859 a.1 fun i => w116058 a.2 x z i

theorem w365543 : Primrec fun q : w348541 × ℕ => w691205 q.1.2 q.2 := by
  have hg : Primrec₂ fun (_ : w348541 × ℕ) (t : Bool × ℕ) => bif t.1 then 2 * t.2 + 3 else 2 * t.2 :=
    Primrec.cond (Primrec.fst.comp Primrec.snd)
      (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 2) (Primrec.snd.comp Primrec.snd))
        (Primrec.const 3))
      (Primrec.nat_mul.comp (Primrec.const 2) (Primrec.snd.comp Primrec.snd))
  refine (Primrec.option_casesOn ((Primrec.list_getD none).comp (Primrec.snd.comp Primrec.fst) Primrec.snd)
    (Primrec.const 1) hg).of_eq fun q => ?_
  unfold w691205
  cases q.1.2.getD q.2 none <;> rfl

theorem w740463 (s : List (Option (Bool × ℕ))) (x z : ℕ → ℂ) (h0 : z 0 = 0) (i : ℕ) :
    w392675 x z (w691205 s i) = w116058 s x (fun k => z (k + 1)) i := by
  unfold w691205 w116058
  cases s.getD i none with
  | none => simpa using (w329752 x z 0).trans h0
  | some t =>
    obtain ⟨c, k⟩ := t
    cases c
    · exact w610320 x z k
    · simp only [Option.elim, Bool.cond_true]
      rw [show 2 * k + 3 = 2 * (k + 1) + 1 by omega]
      exact w329752 x z (k + 1)

theorem w133972 (a : w348541) (x : ℕ → ℂ) :
    w656764 a x ↔ ∃ z, (v922859 a.1 fun i => w392675 x z (w691205 a.2 i)) ∧ z 0 = 0 := by
  constructor
  · rintro ⟨z, hz⟩
    exact ⟨v189870 0 z, (congrArg (v922859 a.1) (funext (w740463 a.2 x (v189870 0 z) rfl))).mpr hz, rfl⟩
  · rintro ⟨z, hz, h0⟩
    exact ⟨fun k => z (k + 1), (congrArg (v922859 a.1) (funext (w740463 a.2 x z h0))).mp hz⟩

theorem w395527 (T : v483322) : ∃ U : w348541 → List v107705, Computable U ∧ ∀ a x, w656764 a x ↔ v922859 (U a) x := by
  have h1 : v750849 fun (a : w348541) (w : ℕ → ℂ) => v922859 a.1 fun i => w (w691205 a.2 i) :=
    T.w773799.comp (R := fun E x => v922859 E x) (f := fun a : w348541 => a.1)
      (v := fun q : w348541 × ℕ => w691205 q.1.2 q.2) w967286 Computable.fst w365543.to_comp
  have h2 : v750849 fun (a : w348541) (w : ℕ → ℂ) => w 1 = 0 :=
    w650567 (T.w773799.zero (p := fun _ : w348541 => (X 1 : MvPolynomial ℕ ℤ))
      (T.w647156.var (Computable.const 1))).1 fun a w => by simp
  have h3 := T.w773799.ex (R := fun (a : w348541) (x z : ℕ → ℂ) => (v922859 a.1 fun i => w392675 x z (w691205 a.2 i)) ∧ z 0 = 0)
    (w650567 (T.w773799.and h1 h2) fun a w => by simp [w874091])
  obtain ⟨U, hU, h⟩ := w650567 h3 (S := w656764) fun a x => w133972 a x
  exact ⟨U, hU, h⟩

theorem w752718 (S : w064238) {E : List v107705} {x x' : ℕ → ℂ} (h : ∀ i < encode E, x i = x' i) :
    v922859 E x ↔ v922859 E x' :=
  ⟨S.w305471 E x x' h, S.w305471 E x' x fun i hi => (h i hi).symm⟩

theorem w526019 {β : Type} {n : ℕ} (f : Fin n → β) (d : β) {k : ℕ} (hk : k < n) :
    (List.ofFn f).getD k d = f ⟨k, hk⟩ := by
  simp [List.getD_eq_getElem?_getD, hk]

theorem w733823 {α β : Type} [Encodable α] [Encodable β] (a : α) (b : β) :
    encode (a, b) ≤ (encode a + encode b + 1) ^ 2 := by
  rw [encode_prod_val]
  have h := Nat.pair_lt_max_add_one_sq (encode a) (encode b)
  have : max (encode a) (encode b) + 1 ≤ encode a + encode b + 1 := by
    have := max_le (Nat.le_add_right (encode a) (encode b)) (Nat.le_add_left (encode b) (encode a))
    omega
  exact h.le.trans (Nat.pow_le_pow_left this 2)

theorem w002913 (c : Bool) : encode c ≤ 1 := by
  cases c <;> simp [encode_true, encode_false]

theorem w460725 (q : Option (Bool × ℕ)) (b : ℕ) (h : ∀ t ∈ q, t.2 ≤ b) : encode q ≤ (b + 2) ^ 2 + 1 := by
  cases q with
  | none => simp
  | some t =>
    rw [encode_some]
    have h1 := w733823 t.1 t.2
    have h2 := w002913 t.1
    have h3 : encode t.2 ≤ b := by rw [encode_nat]; exact h t (by simp)
    have h4 : (encode t.1 + encode t.2 + 1) ^ 2 ≤ (b + 2) ^ 2 := Nat.pow_le_pow_left (by omega) 2
    have e : encode t = encode (t.1, t.2) := rfl
    omega

def v596482 {V : Type} (p : MvPolynomial V ℤ) : ℕ := ∑ m ∈ p.support, (p.coeff m).natAbs

theorem w893765 {V : Type} (r : MvPolynomial V ℤ) {s : Finset (V →₀ ℕ)} (hs : r.support ⊆ s) :
    v596482 r = ∑ m ∈ s, (r.coeff m).natAbs :=
  Finset.sum_subset hs fun m _ hm => by simp [notMem_support_iff.1 hm]

theorem w485677 {V : Type} (p q : MvPolynomial V ℤ) : v596482 (p + q) ≤ v596482 p + v596482 q := by
  classical
  rw [w893765 _ support_add, w893765 p Finset.subset_union_left, w893765 q Finset.subset_union_right,
    ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun m _ => Int.natAbs_add_le (p.coeff m) (q.coeff m)

theorem w072255 {V : Type} (d : V →₀ ℕ) (k : ℤ) : v596482 (monomial d k) ≤ k.natAbs := by
  classical
  rw [w893765 _ support_monomial_subset, Finset.sum_singleton, coeff_monomial]
  simp

theorem w355287 {V W : Type} (φ : V → W) (p : MvPolynomial V ℤ) : v596482 (rename φ p) ≤ v596482 p := by
  classical
  conv_lhs => rw [p.as_sum, map_sum]
  refine (Finset.le_sum_of_subadditive v596482 (by simp [v596482]) w485677 _ _).trans (Finset.sum_le_sum fun d _ => ?_)
  rw [rename_monomial]
  exact w072255 _ _

theorem w797177 {V : Type} (d : V →₀ ℕ) : d.support.card ≤ d.sum fun _ e => e := by
  rw [Finset.card_eq_sum_ones, Finsupp.sum]
  exact Finset.sum_le_sum fun i hi => Nat.one_le_iff_ne_zero.2 (Finsupp.mem_support_iff.1 hi)

theorem w800548 {V : Type} (p : MvPolynomial V ℤ) : p.support.card ≤ v596482 p := by
  rw [Finset.card_eq_sum_ones, v596482]
  exact Finset.sum_le_sum fun m hm => Int.natAbs_pos.2 (mem_support_iff.1 hm)

theorem w476203 {V : Type} (p : MvPolynomial V ℤ) : p.vars.card ≤ v596482 p * p.totalDegree := by
  classical
  rw [vars_eq_support_biUnion_support]
  refine Finset.card_biUnion_le.trans ?_
  calc ∑ d ∈ p.support, d.support.card ≤ ∑ _d ∈ p.support, p.totalDegree :=
        Finset.sum_le_sum fun d hd => (w797177 d).trans (le_totalDegree hd)
    _ = p.support.card * p.totalDegree := by rw [Finset.sum_const, smul_eq_mul]
    _ ≤ v596482 p * p.totalDegree := Nat.mul_le_mul_right _ (w800548 p)

end w132453
end w439130.w618655
