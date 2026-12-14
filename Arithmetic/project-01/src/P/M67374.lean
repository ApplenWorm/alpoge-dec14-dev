import P.M67081

namespace w823596

open w823596.K MvPolynomial

theorem w639955 {ι : Type} {f g : v425721}
    (hf : v282432 (fun _ _ _ x => x none = f.eval fun i => x (some i) : w823596.K.v667774 ℤ (Option ℕ)))
    (hg : v282432 (fun _ _ _ x => x none = g.eval fun i => x (some i) : w823596.K.v667774 ℤ (Option ℕ))) (s : ℕ → ι)
    {Q : ∀ (Ω : Type) [Field Ω], (ι → Ω) → Ω → Ω → Prop}
    (hQ : v282432 (fun Ω _ _ x => Q Ω (fun i => x (.inl i)) (x (.inr true)) (x (.inr false)) :
      w823596.K.v667774 ℤ (ι ⊕ Bool))) :
    v282432 (fun Ω _ _ x => Q Ω x (f.eval fun i => x (s i)) (g.eval fun i => x (s i)) : w823596.K.v667774 ℤ ι) :=
  (v282432.ex (P := fun Ω _ _ x (y : Bool → Ω) => (y true = f.eval fun i => x (s i)) ∧
      (y false = g.eval fun i => x (s i)) ∧ Q Ω x (y true) (y false))
    ((hf.v182645 fun o => o.elim (.inr true) fun i => .inl (s i)).v873474
      ((hg.v182645 fun o => o.elim (.inr false) fun i => .inl (s i)).v873474 hQ))).congr
    fun _ _ _ _ _ => ⟨fun ⟨_, a, b, c⟩ => a ▸ b ▸ c, fun c => ⟨fun t => cond t _ _, rfl, rfl, c⟩⟩

theorem w107867 (t : v425721) :
    v282432 (fun _ _ _ x => x none = t.eval fun i => x (some i) : w823596.K.v667774 ℤ (Option ℕ)) := by
  induction t with
  | var i => exact (v282432.eq (X none) (X (some i))).congr fun _ _ _ _ _ => by simp [v425721.eval]
  | nat n => exact (v282432.eq (X none) n).congr fun _ _ _ _ _ => by simp [v425721.eval]
  | add a b ha hb =>
    exact w639955 ha hb some (Q := fun _ _ x y z => x none = y + z)
      ((v282432.eq (X (.inl none)) (X (.inr true) + X (.inr false))).congr fun _ _ _ _ _ => by simp)
  | mul a b ha hb =>
    exact w639955 ha hb some (Q := fun _ _ x y z => x none = y * z)
      ((v282432.eq (X (.inl none)) (X (.inr true) * X (.inr false))).congr fun _ _ _ _ _ => by simp)
  | neg a ha =>
    exact w639955 ha ha some (Q := fun _ _ x y _ => x none = -y)
      ((v282432.eq (X (.inl none)) (-X (.inr true))).congr fun _ _ _ _ _ => by simp)
  | inv a ha =>
    refine w639955 ha ha some (Q := fun _ _ x y _ => x none = y⁻¹)
      (((v282432.eq (X (.inl none) * X (.inr true)) 1).v458903 ((v282432.eq (X (.inl none)) 0).v873474
        (v282432.eq (X (.inr true)) 0))).congr fun _ _ _ _ x => ?_)
    simp only [eval₂_mul, eval₂_X, eval₂_one, eval₂_zero]
    refine ⟨?_, fun h => ?_⟩
    · rintro (h | ⟨h, k⟩)
      · exact eq_inv_of_mul_eq_one_left h
      · rw [h, k, inv_zero]
    · by_cases k : x (.inr true) = 0 <;> simp [h, k]

theorem w275386 (φ : w651995) : v282432 (fun _ _ _ x => φ.w165908 ∅ ∅ x : w823596.K.v667774 ℤ ℕ) := by
  induction φ with
  | eq a b =>
    exact w639955 (w107867 a) (w107867 b) id (Q := fun _ _ _ y z => y = z)
      ((v282432.eq (X (.inr true)) (X (.inr false))).congr fun _ _ _ _ _ => by simp)
  | base a => exact v282432.const False
  | int a => exact v282432.const False
  | not a ha => exact ha.v560486
  | and a b ha hb => exact ha.v873474 hb
  | ex a ha =>
    refine v282432.w574912 (P := fun Ω _ _ x y => a.w165908 ∅ ∅ fun i => Nat.casesOn (motive := fun _ => Ω) i y x)
      ((ha.v182645 fun i => Nat.casesOn (motive := fun _ => Option ℕ) i none some).congr fun _ _ _ _ x => iff_of_eq ?_)
    congr 1
    funext i
    cases i <;> rfl
  | w876644 l a ha => exact ha.v182645 fun i => l.getD i 0

section
variable {Ω : Type} [Field Ω] {P O : Set Ω}

theorem w644653 (n : ℕ) (φ : w651995) (v : ℕ → Ω) :
    (w651995.ex^[n] φ).w165908 P O v ↔ ∃ w : List Ω, w.length = n ∧ φ.w165908 P O (v987712 w v) := by
  induction n generalizing φ with
  | zero => simp [w063139]
  | succ n ih =>
    rw [Function.iterate_succ_apply, ih]
    constructor
    · rintro ⟨w, hw, x, hx⟩
      exact ⟨x :: w, by simp [hw], by rwa [w900974]⟩
    · rintro ⟨_ | ⟨x, w⟩, hw, hx⟩
      · simp at hw
      · exact ⟨w, by simpa using hw, x, by rwa [w900974] at hx⟩

def w441287 (φ : w651995) : w651995 := .not (w651995.ex^[φ.v775217 + 1] φ.not)

theorem w688326 (φ : w651995) (v : ℕ → Ω) : (w441287 φ).w165908 P O v ↔ ∀ w, φ.w165908 P O w := by
  rw [w441287, w651995.w165908, w644653]
  refine ⟨fun h w => by_contra fun k => h ⟨(List.range (φ.v775217 + 1)).map w, by simp, fun c => k ?_⟩,
    fun h ⟨_, _, k⟩ => k (h _)⟩
  refine (w454465.w727958 φ fun i hi => ?_).1 c
  simp [v987712, Nat.lt_succ_of_le hi]

def w628173 (l : List ℕ) : v425721 :=
  l.foldr (fun i s => .add (.mul s (.var 0)) (.var (i + 1))) (.nat 1)

theorem w080028 (n : ℕ) (x : Ω) (v : ℕ → Ω) : (w628173 (List.range n)).eval (fun i => Nat.casesOn i x v) =
    x ^ n + ∑ i ∈ Finset.range n, v i * x ^ i := by
  suffices ∀ s : v425721, ((List.range n).foldr (fun i s => v425721.add (.mul s (.var 0)) (.var (i + 1))) s).eval
      (fun i => Nat.casesOn i x v) = s.eval (fun i => Nat.casesOn i x v) * x ^ n +
        ∑ i ∈ Finset.range n, v i * x ^ i by simpa [v425721.eval, w628173] using this (.nat 1)
  induction n with
  | zero => simp
  | succ n ih =>
    intro s
    rw [List.range_succ, List.foldr_append, ih, Finset.sum_range_succ]
    simp only [List.foldr, v425721.eval, Nat.rec_zero]
    ring

def w536160 (n : ℕ) : w651995 := .and (.and (.not (.base (.var 0))) (.not (.int (.var 0))))
  (.ex (.eq (w628173 (List.range (n + 1))) (.nat 0)))

open Polynomial in
theorem w339184 : (∀ n v, (w536160 n).w165908 P O v) ↔ P = ∅ ∧ O = ∅ ∧ IsAlgClosed Ω := by
  have e (n) (v : ℕ → Ω) : (w536160 n).w165908 P O v ↔ (v 0 ∉ P ∧ v 0 ∉ O) ∧
      ∃ x, x ^ (n + 1) + ∑ i ∈ Finset.range (n + 1), v i * x ^ i = 0 :=
    and_congr_right' (exists_congr fun x => by rw [← w080028, ← Nat.cast_zero (R := Ω)]; rfl)
  simp only [e]
  refine ⟨fun h => ⟨Set.eq_empty_of_forall_notMem fun x => (h 0 fun _ => x).1.1,
    Set.eq_empty_of_forall_notMem fun x => (h 0 fun _ => x).1.2,
    .of_exists_root _ fun p m i => ?_⟩, ?_⟩
  · obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero i.natDegree_pos.ne'
    obtain ⟨x, hx⟩ := (h n p.coeff).2
    refine ⟨x, ?_⟩
    rw [m.as_sum, hn]
    simpa [Polynomial.eval_finsetSum] using hx
  · rintro ⟨rfl, rfl, _⟩ n v
    refine ⟨⟨id, id⟩, ?_⟩
    obtain ⟨x, hx⟩ := IsAlgClosed.exists_root
      (Polynomial.X ^ (n + 1) + ∑ i ∈ Finset.range (n + 1), Polynomial.C (v i) * Polynomial.X ^ i) (by
        rw [degree_add_eq_left_of_degree_lt, degree_X_pow]
        · exact_mod_cast n.succ_ne_zero
        · rw [degree_X_pow]
          refine (degree_sum_le _ _).trans_lt ((Finset.sup_lt_iff (WithBot.bot_lt_coe _)).2 fun i hi =>
            (degree_C_mul_X_pow_le _ _).trans_lt ?_)
          exact_mod_cast Finset.mem_range.1 hi)
    exact ⟨x, by simpa [Polynomial.eval_finsetSum] using hx⟩

end

variable {A : Type} [Primcodable A]

theorem w014674 {φ : A → w651995} (h : Computable fun a => (φ a).v775217) :
    REPred fun a => ∀ (Ω : Type) [Field Ω] [IsAlgClosed Ω] (v : ℕ → Ω), (φ a).w165908 ∅ ∅ v := by
  have h1 : Computable fun x : ℕ × ℕ => (w628173 (List.range (x.2 + 1))).v775217 :=
    (w686899.foldr (f := fun x : ℕ × ℕ => List.range (x.2 + 1)) (by fun_prop)
      (h := fun _ i s => Nat.pair 2 (Nat.pair (Nat.pair 3 (Nat.pair s (Nat.pair 0 0)))
        (Nat.pair 0 (i + 1)))) (s := fun _ => Nat.pair 1 1) (by fun_prop) (by fun_prop)).of_eq
      fun x => by
        rw [w628173]
        induction List.range (x.2 + 1) with
        | nil => rfl
        | cons b l ih => rw [List.foldr_cons, ih]; rfl
  have h2 : Computable fun x : ℕ × ℕ => (w536160 x.2).v775217 :=
    w686899.v756711 (.const 4) (w686899.v756711 (.const _) (w686899.v756711 (.const 5)
      (w686899.v756711 (.const 0) (w686899.v756711 h1 (.const _)))))
  have h3 : Computable fun a => (w441287 (φ a)).v775217 :=
    w686899.v756711 (.const 3) ((w686899.iterate (h := fun _ c => Nat.pair 5 c)
      (w686899.v756711 (.const 5) Computable.snd) (w686899.add h (.const 1)) (w686899.v756711 (.const 3) h)).of_eq
        fun a => by
          induction (φ a).v775217 + 1 with
          | zero => rfl
          | succ n ih => simp only [Function.iterate_succ_apply', ih, w651995.v775217])
  refine (w454763.w813258 (w065869 h2) ((Computable.const 0).pair h3)).of_eq fun a =>
    ⟨?_, fun k => ⟨_, rfl, fun Ω _ P O m => ?_⟩⟩
  · rintro ⟨ψ, e, k⟩ Ω _ _
    rw [w594954 e] at k
    exact (w688326 _ _).1 (k Ω ∅ ∅ (w339184.2 ⟨rfl, rfl, ‹_›⟩))
  · obtain ⟨rfl, rfl, _⟩ := w339184.1 m
    exact (w688326 _ _).2 (k Ω)

theorem w437374 (q : PrimeSpectrum (MvPolynomial ℕ ℤ)) : ∃ (Ω : Type) (_ : Field Ω) (_ : IsAlgClosed Ω)
    (x : ℕ → Ω), RingHom.ker (eval₂Hom (Int.castRingHom Ω) x) = q.asIdeal := by
  let L := AlgebraicClosure (FractionRing (MvPolynomial ℕ ℤ ⧸ q.asIdeal))
  let l : MvPolynomial ℕ ℤ →+* L := ((algebraMap _ L).comp
    (algebraMap _ (FractionRing (MvPolynomial ℕ ℤ ⧸ q.asIdeal)))).comp (Ideal.Quotient.mk q.asIdeal)
  refine ⟨L, _, inferInstance, fun i => l (X i), ?_⟩
  rw [show eval₂Hom (Int.castRingHom L) (fun i => l (X i)) = l from
    ringHom_ext (fun a => by simp) fun i => by simp,
    RingHom.ker_comp_of_injective _ (f := (algebraMap _ L).comp _)
      ((algebraMap (FractionRing (MvPolynomial ℕ ℤ ⧸ q.asIdeal)) L).injective.comp (IsFractionRing.injective _ _)),
    Ideal.mk_ker]

end w823596
