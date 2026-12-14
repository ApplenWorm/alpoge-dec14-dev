module

public import P.M89947

@[expose] public section

open Finset
noncomputable section
namespace w357961.v174784.w142066

section tot
variable (a : w930260) {M : Type} [Fintype M] (v₀ : a.V)

theorem w587317 {Q : Type} [Fintype Q] [DecidableEq Q] (c : a.X v₀ → M) (q : Q → v297605) (z) :
    (a.w426217 v₀ c q).v764731 z = a.v764731 fun v => z (.inl v) := by
  have : (a.w426217 v₀ c q).v764731 z = (∑ v, a.wt v (z (.inl v)) + ∑ _p : Q, 0) + a.w579066 :=
    congrArg (· + a.w579066) (Fintype.sum_sum_type _)
  simpa [w930260.v764731] using this

theorem w515109 (g : a.X v₀ → ℝ) (x) : (a.w998683 v₀ g).v764731 x = a.v764731 x + g (x v₀) := by
  have : (a.w998683 v₀ g).v764731 x = ∑ v : a.V, (a.wt v (x v) + if h : v = v₀ then g (h ▸ x v) else 0) + a.w579066 := by
    congr!
  rw [this, sum_add_distrib, Finset.sum_dite_eq']
  simp only [mem_univ, ite_true, w930260.v764731]
  ring

theorem w172641 (c : a.X v₀ → M) (Y : M → w930260) (z) : (a.v509552 v₀ c Y).v764731 z =
    a.v764731 (fun v => z (.inl v)) + (Y (c (z (.inl v₀)))).w579066 +
      ∑ m, ∑ v, Option.elim (z (.inr ⟨m, v⟩)) 0 ((Y m).wt v) := by
  have : (a.v509552 v₀ c Y).v764731 z =
      (∑ v : a.V, (a.wt v (z (.inl v)) + if h : v = v₀ then (Y (c (h ▸ z (.inl v)))).w579066 else 0) +
        ∑ p : Σ m, (Y m).V, Option.elim (z (.inr p)) 0 ((Y p.1).wt p.2)) + a.w579066 := by
    refine (congrArg (· + a.w579066) (Fintype.sum_sum_type _)).trans ?_
    congr!
  rw [this, sum_add_distrib, Finset.sum_dite_eq', Fintype.sum_sigma]
  simp only [mem_univ, ite_true, w930260.v764731]
  ring
end tot

def triv : w930260 := w930260.v791575 (V := Empty) Unit Empty.elim

theorem w013715 (x) : triv.T x = 1 := by simp [triv, w930260.v791575]

theorem w485660 : triv.T ≠ 0 := fun h => one_ne_zero ((w013715 fun u : Empty => u.elim).symm.trans (congrFun h _))

namespace w943200
variable {H : w501933} {K K' : Type} [Fintype K] [Fintype K']

open Classical in
@[reducible] def w386586 (H : w501933) (K : Type) [Fintype K] : w943200 H K where
  O := Unit
  Z := K
  T _ b k x := if b = k ∧ x = H.blank then 1 else 0
  w _ := 0

variable (P : w943200 H K') (Z : w943200 H K) (h s : ℝ)

def v236714 : Bool → w930260 := Bool.rec triv (P.w895386 h h)

def w795022 : w930260 := ((w386586 H K ⊞ Z).w895386 h s).v509552 .o (w501155 (w386586 H K) Z h s .o) (v236714 P h)

def w851062 : w930260 := ((P.w263080 K ⊞ Z).w895386 h s).w426217 .o (w501155 (P.w263080 K) Z h s .o) H.d

def w245155 (a : P.O ⊕ Z.O) (b : ((P.Z × K') × K) ⊕ Z.Z) (k : K) (x : ∀ l, H.X l) (β : H.L → Bool) :
    ∀ v, (w851062 P Z h s).X v := Sum.rec (w651222.v750602 a b k x) β

def w247965 (a : Unit ⊕ Z.O) (b : K ⊕ Z.Z) (k : K) (x : ∀ l, H.X l) (y : ∀ v, Option ((P.w895386 h h).X v)) :
    ∀ v, (w795022 P Z h s).X v :=
  Sum.rec (w651222.v750602 a b k x) fun p => match p with
    | ⟨false, e⟩ => e.elim
    | ⟨true, v⟩ => y v

theorem w299774 (x : ∀ v, (w851062 P Z h s).X v) : ∃ a b k y β, x = w245155 P Z h s a b k y β :=
  ⟨x (.inl .o), x (.inl .z), x (.inl .t), fun l => x (.inl (.w759487 l)), fun l => x (.inr l), by
    funext v; rcases v with (_ | _ | _ | _) | _ <;> rfl⟩

theorem w143166 (x : ∀ v, (w795022 P Z h s).X v) : ∃ a b k x' y, x = w247965 P Z h s a b k x' y :=
  ⟨x (.inl .o), x (.inl .z), x (.inl .t), fun l => x (.inl (.w759487 l)), fun v => x (.inr ⟨true, v⟩), by
    funext v
    rcases v with (_ | _ | _ | _) | ⟨_ | _, v⟩
    exacts [rfl, rfl, rfl, rfl, v.elim, rfl]⟩

def w005253 (a : P.O ⊕ Z.O) (b : ((P.Z × K') × K) ⊕ Z.Z) (x : ∀ l, H.X l) (β : H.L → Bool) :
    ∀ v, Option ((P.w895386 h h).X v) :=
  w651222.rec a.getLeft? (b.getLeft?.map (·.1.1)) (b.getLeft?.map (·.1.2)) fun l => if β l then some (x l) else none

def w816674 (x : ∀ l, H.X l) (β : H.L → Bool) : ∀ l, H.X l := fun l => if β l then H.blank l else x l

def split (x : ∀ v, (w851062 P Z h s).X v) : ∀ v, (w795022 P Z h s).X v :=
  w247965 P Z h s (Sum.map (fun _ => ()) id (x (.inl .o))) (Sum.map (·.2) id (x (.inl .z))) (x (.inl .t))
    (w816674 (fun l => x (.inl (.w759487 l))) fun l => x (.inr l))
    (w005253 P Z h (x (.inl .o)) (x (.inl .z)) (fun l => x (.inl (.w759487 l))) fun l => x (.inr l))

theorem w575920 (a b k x β) : split P Z h s (w245155 P Z h s a b k x β) =
    w247965 P Z h s (a.map (fun _ => ()) id) (b.map (·.2) id) k (w816674 x β) (w005253 P Z h a b x β) := rfl

theorem w784270 : Loc (w851062 P Z h s) (w795022 P Z h s) (split P Z h s) := by
  rintro ((_ | _ | _ | l) | ⟨_ | _, v⟩) x₁ x₂ e
  · exact congrArg (Sum.map (fun _ => ()) id) (e (.inl .o) rfl)
  · exact congrArg (Sum.map Prod.snd id) (e (.inl .z) rfl)
  · exact e (.inl .t) rfl
  · exact congrArg₂ (fun (β : Bool) (x : H.X l) => if β then H.blank l else x) (e (.inr l) rfl)
      (e (.inl (.w759487 l)) rfl)
  · exact v.elim
  · rcases v with _ | _ | _ | l
    · exact congrArg Sum.getLeft? (e (.inl .o) rfl)
    · exact congrArg (fun b : ((P.Z × K') × K) ⊕ Z.Z => b.getLeft?.map (·.1.1)) (e (.inl .z) rfl)
    · exact congrArg (fun b : ((P.Z × K') × K) ⊕ Z.Z => b.getLeft?.map (·.1.2)) (e (.inl .z) rfl)
    · exact congrArg₂ (fun (β : Bool) (x : H.X l) => if β then some x else none) (e (.inr l) rfl)
        (e (.inl (.w759487 l)) rfl)

theorem w803393 : Function.Injective (split P Z h s) := by
  intro x x' e
  obtain ⟨a, b, k, x, β, rfl⟩ := w299774 P Z h s x
  obtain ⟨a', b', k', x', β', rfl⟩ := w299774 P Z h s x'
  have a1 : a.map (fun _ => ()) id = a'.map (fun _ => ()) id := congrFun e (.inl .o)
  have a2 : a.getLeft? = a'.getLeft? := congrFun e (.inr ⟨true, .o⟩)
  have w747348 : b.map (·.2) id = b'.map (·.2) id := congrFun e (.inl .z)
  have w583709 : b.getLeft?.map (·.1.1) = b'.getLeft?.map (·.1.1) := congrFun e (.inr ⟨true, .z⟩)
  have w462446 : b.getLeft?.map (·.1.2) = b'.getLeft?.map (·.1.2) := congrFun e (.inr ⟨true, .t⟩)
  have w456038 : k = k' := congrFun e (.inl .t)
  have x1 : ∀ l, β l = β' l ∧ x l = x' l := fun l => by
    have e1 : (if β l then H.blank l else x l) = if β' l then H.blank l else x' l := congrFun e (.inl (.w759487 l))
    have e2 : (if β l then some (x l) else none) = if β' l then some (x' l) else none :=
      congrFun e (.inr ⟨true, .w759487 l⟩)
    cases h1 : β l <;> cases h2 : β' l <;> simp_all
  obtain rfl : a = a' := by rcases a with a | a <;> rcases a' with a' | a' <;> simp_all
  obtain rfl : b = b' := by
    rcases b with ⟨⟨_, _⟩, _⟩ | b <;> rcases b' with ⟨⟨_, _⟩, _⟩ | b' <;> simp_all
  obtain rfl : β = β' := funext fun l => (x1 l).1
  obtain rfl : x = x' := funext fun l => (x1 l).2
  rw [w456038]

open Classical in
theorem w920282 (a b k x β) : (w851062 P Z h s).T (w245155 P Z h s a b k x β) =
    if ∀ l, β l = a.isLeft then (P.w263080 K ⊞ Z).T a b k x else 0 := by
  exact ite_congr rfl (fun _ => rfl) fun _ => rfl

theorem w331349 {a b k x y a' b' k' x'} (hy : ∀ v, y v = some (w651222.v750602 a' b' k' x' v)) :
    w930260.w088085 (X := fun m => (v236714 P h m).X) true (v236714 P h true).T (fun p => w247965 P Z h s a b k x y (.inr p)) =
      P.T a' b' k' x' :=
  w844210 (X := fun m => (v236714 P h m).X) (i := true) (x := w651222.v750602 a' b' k' x')
    (by rintro (_ | _) l hj; exacts [l.elim, absurd rfl hj]) hy

theorem w557798 {a b k x y} (hy : ∀ v, y v = none) :
    w930260.w088085 (X := fun m => (v236714 P h m).X) false (v236714 P h false).T (fun p => w247965 P Z h s a b k x y (.inr p)) = 1 :=
  (w844210 (x := fun e : Empty => e.elim) (by rintro (_ | _) l hj; exacts [absurd rfl hj, hy l])
    fun e : Empty => e.elim).trans (w013715 _)

theorem w620662 (a b k x y) : (w795022 P Z h s).T (w247965 P Z h s a b k x y) = (w386586 H K ⊞ Z).T a b k x *
    w930260.w088085 (X := fun m => (v236714 P h m).X) a.isLeft (v236714 P h a.isLeft).T fun p => w247965 P Z h s a b k x y (.inr p) :=
  rfl

theorem w380544 {a b k x y} (hx : (w795022 P Z h s).T (w247965 P Z h s a b k x y) ≠ 0) :
    (a = .inl () ∧ b = .inl k ∧ x = H.blank ∧ ∃ a' b' k' x', ∀ v, y v = some (w651222.v750602 a' b' k' x' v)) ∨
      (∃ a' b', a = .inr a' ∧ b = .inr b' ∧ ∀ v, y v = none) := by
  classical
  rw [w620662] at hx
  have h1 := left_ne_zero_of_mul hx
  have h2 := w614272 (right_ne_zero_of_mul hx)
  rcases a with a | a <;> rcases b with b | b
  · obtain ⟨rfl, rfl⟩ := (ite_ne_right_iff.1 h1).1
    obtain ⟨-, y', hy, -⟩ := h2
    obtain ⟨a', b', k', x', rfl⟩ := w651222.w739677 y'
    exact .inl ⟨rfl, rfl, rfl, a', b', k', x', hy⟩
  · exact absurd rfl h1
  · exact absurd rfl h1
  · exact .inr ⟨a, b, rfl, rfl, fun v => h2.1 true v (by simp)⟩

theorem w247318 (a b k' k x) : split P Z h s (w245155 P Z h s (.inl a) (.inl ((b, k'), k)) k x fun _ => true) =
    w247965 P Z h s (.inl ()) (.inl k) k H.blank fun v => some (w651222.v750602 a b k' x v) := by
  rw [w575920]
  congr 1
  funext v
  cases v <;> rfl

theorem w984779 (a b k x) : split P Z h s (w245155 P Z h s (.inr a) (.inr b) k x fun _ => false) =
    w247965 P Z h s (.inr a) (.inr b) k x fun _ => none := by
  rw [w575920]
  congr 1
  funext v
  cases v <;> rfl

theorem w754550 (x) (hx : (w795022 P Z h s).T x ≠ 0) : (∃ a b k' k y,
    x = split P Z h s (w245155 P Z h s (.inl a) (.inl ((b, k'), k)) k y fun _ => true)) ∨
      ∃ a b k y, x = split P Z h s (w245155 P Z h s (.inr a) (.inr b) k y fun _ => false) := by
  obtain ⟨a, b, k, x, y, rfl⟩ := w143166 P Z h s x
  rcases w380544 P Z h s hx with ⟨rfl, rfl, rfl, a', b', k', x', hy⟩ | ⟨a', b', rfl, rfl, hy⟩
  · exact .inl ⟨a', b', k', k, x', by rw [w247318, funext hy]⟩
  · exact .inr ⟨a', b', k, x, by rw [w984779, funext hy]⟩

theorem w330164 (x) (hx : (w851062 P Z h s).T x ≠ 0) :
    (∃ a b k' k y, x = w245155 P Z h s (.inl a) (.inl ((b, k'), k)) k y fun _ => true) ∨
      ∃ a b k y, x = w245155 P Z h s (.inr a) (.inr b) k y fun _ => false := by
  classical
  obtain ⟨a, b, k, x, β, rfl⟩ := w299774 P Z h s x
  rw [w920282] at hx
  obtain ⟨h1, h2⟩ := ite_ne_right_iff.1 hx
  obtain rfl : β = fun _ => a.isLeft := funext h1
  rcases a with a | a <;> rcases b with ⟨⟨b, k'⟩, k''⟩ | b
  · obtain rfl : k'' = k := (ite_ne_right_iff.1 h2).1
    exact .inl ⟨_, _, _, _, _, rfl⟩
  · exact absurd rfl h2
  · exact absurd rfl h2
  · exact .inr ⟨_, _, _, _, rfl⟩

theorem w610386 (a b k' k x) : (w851062 P Z h s).T (w245155 P Z h s (.inl a) (.inl ((b, k'), k)) k x fun _ => true) =
    (w795022 P Z h s).T (split P Z h s (w245155 P Z h s (.inl a) (.inl ((b, k'), k)) k x fun _ => true)) := by
  rw [w247318, w620662, w920282]
  exact Eq.trans (by simp) (congrArg _ (w331349 P Z h s fun _ => rfl).symm)

theorem w364190 (a b k x) : (w851062 P Z h s).T (w245155 P Z h s (.inr a) (.inr b) k x fun _ => false) =
    (w795022 P Z h s).T (split P Z h s (w245155 P Z h s (.inr a) (.inr b) k x fun _ => false)) := by
  rw [w984779, w620662, w920282]
  exact Eq.trans (by simp) (congrArg _ (w557798 P Z h s fun _ => rfl).symm)

theorem w079601 (x) : (w851062 P Z h s).T x = (w795022 P Z h s).T (split P Z h s x) := by
  by_cases h1 : (w851062 P Z h s).T x = 0
  · by_contra w713276
    rcases w754550 P Z h s _ fun h2 => w713276 (h1.trans h2.symm) with ⟨a, b, k', k, y, e⟩ | ⟨a, b, k, y, e⟩
    · exact w713276 (w803393 P Z h s e ▸ w610386 P Z h s a b k' k y)
    · exact w713276 (w803393 P Z h s e ▸ w364190 P Z h s a b k y)
  · rcases w330164 P Z h s x h1 with ⟨a, b, k', k, y, rfl⟩ | ⟨a, b, k, y, rfl⟩
    exacts [w610386 P Z h s a b k' k y, w364190 P Z h s a b k y]

theorem w851597 (a b k x y) : (w795022 P Z h s).v764731 (w247965 P Z h s a b k x y) =
    (w386586 H K ⊞ Z).w a + ∑ l, H.wt l (x l) + ∑ v, (y v).elim 0 ((P.w895386 h h).wt v) := by
  have h0 : ∀ m, (v236714 P h m).w579066 = 0 := by rintro (_ | _) <;> rfl
  refine (w172641 _ _ _ _ _).trans ?_
  rw [h0, add_zero, Fintype.sum_bool, ← w286129 (w386586 H K ⊞ Z) h s a b k x]
  congr 1
  exact add_eq_left.2 (Fintype.sum_empty (ι := Empty) _)

theorem w512342 (x) (hx : (w851062 P Z h s).T x ≠ 0) : (w851062 P Z h s).v764731 x = (w795022 P Z h s).v764731 (split P Z h s x) := by
  refine (w587317 _ _ _ _ _).trans ?_
  rcases w330164 P Z h s x hx with ⟨a, b, k', k, y, rfl⟩ | ⟨a, b, k, y, rfl⟩
  · rw [w247318, w851597]
    refine (w286129 (P.w263080 K ⊞ Z) h s _ _ _ _).trans ?_
    have := w286129 P h h a b k' y
    simp only [w930260.v764731, add_zero] at this
    simp [H.w123660, this]
  · rw [w984779, w851597]
    refine (w286129 (P.w263080 K ⊞ Z) h s _ _ _ _).trans ?_
    simp

theorem w764228 : (w851062 P Z h s).w671985 (w795022 P Z h s) ∧ (w795022 P Z h s).w671985 (w851062 P Z h s) :=
  w151074 (split P Z h s) (w784270 P Z h s) (w803393 P Z h s) (w079601 P Z h s)
    (fun x hx => by rcases w754550 P Z h s x hx with ⟨_, _, _, _, _, e⟩ | ⟨_, _, _, _, e⟩ <;> exact ⟨_, e.symm⟩)
    (w512342 P Z h s)

end w943200
end w357961.v174784.w142066
