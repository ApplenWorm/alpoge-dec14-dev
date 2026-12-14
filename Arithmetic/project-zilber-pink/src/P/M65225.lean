module

public import P.M89947

@[expose] public section

open Finset
noncomputable section
namespace w357961.v174784.w142066

section tot
variable (a : w930260) {M : Type} [Fintype M] (v₀ : a.V)

private theorem w587317 {Q : Type} [Fintype Q] [DecidableEq Q] (c : a.X v₀ → M) (q : Q → v297605)
    (z) : (a.w426217 v₀ c q).v764731 z = a.v764731 fun v => z (.inl v) := by
  change (∑ v : a.V ⊕ Q, _) + _ = _
  simp [w930260.v764731, w930260.w426217, Fintype.sum_sum_type]

private theorem w172641 (c : a.X v₀ → M) (Y : M → w930260)
    (z : ∀ v, (a.v509552 v₀ c Y).X v) : (a.v509552 v₀ c Y).v764731 z = a.v764731 (fun v => z (.inl v)) +
      ((Y (c (z (.inl v₀)))).w579066 + ∑ p : Σ m, (Y m).V, (z (.inr p)).elim 0 ((Y p.1).wt p.2)) := by
  change (∑ v : a.V ⊕ Σ m, (Y m).V, _) + _ = _
  simp [w930260.v764731, w930260.v509552, Fintype.sum_sum_type, sum_add_distrib, sum_dite_eq']
  ring

end tot

def triv : w930260 := w930260.v791575 (V := Empty) Unit Empty.elim

theorem w013715 (x) : triv.T x = 1 := by simp [triv, w930260.v791575]

theorem w485660 : triv.T ≠ 0 := fun h => by
  simpa [w013715] using congrFun h fun e => Empty.elim e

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

def w245155 (a : P.O ⊕ Z.O) (b : ((P.Z × K') × K) ⊕ Z.Z) (k : K) (x : ∀ l, H.X l)
    (β : H.L → Bool) : ∀ v, (w851062 P Z h s).X v := Sum.rec (w651222.v750602 a b k x) β

def w247965 (a : Unit ⊕ Z.O) (b : K ⊕ Z.Z) (k : K) (x : ∀ l, H.X l)
    (y : ∀ v, Option ((P.w895386 h h).X v)) : ∀ v, (w795022 P Z h s).X v :=
  Sum.rec (w651222.v750602 a b k x) fun p => match p with
    | ⟨false, e⟩ => e.elim
    | ⟨true, v⟩ => y v

theorem w299774 (x : ∀ v, (w851062 P Z h s).X v) :
    ∃ a b k y β, x = w245155 P Z h s a b k y β :=
  ⟨x (.inl .o), x (.inl .z), x (.inl .t), fun l => x (.inl (.w759487 l)), fun l => x (.inr l),
    funext fun v => by rcases v with (_ | _ | _ | _) | _ <;> rfl⟩

theorem w143166 (x : ∀ v, (w795022 P Z h s).X v) : ∃ a b k x' y, x = w247965 P Z h s a b k x' y :=
  ⟨x (.inl .o), x (.inl .z), x (.inl .t), fun l => x (.inl (.w759487 l)),
    fun v => x (.inr ⟨true, v⟩), funext fun v => by
      rcases v with (_ | _ | _ | _) | ⟨_ | _, v⟩ <;> first | rfl | exact Empty.elim v⟩

def w005253 (a : P.O ⊕ Z.O) (b : ((P.Z × K') × K) ⊕ Z.Z) (x : ∀ l, H.X l) (β : H.L → Bool) :
    ∀ v, Option ((P.w895386 h h).X v) :=
  w651222.rec a.getLeft? (b.getLeft?.map (·.1.1)) (b.getLeft?.map (·.1.2))
    fun l => if β l then some (x l) else none

def w816674 (x : ∀ l, H.X l) (β : H.L → Bool) : ∀ l, H.X l :=
  fun l => if β l then H.blank l else x l

def split (x : ∀ v, (w851062 P Z h s).X v) : ∀ v, (w795022 P Z h s).X v :=
  w247965 P Z h s (Sum.map (fun _ => ()) id (x (.inl .o))) (Sum.map (·.2) id (x (.inl .z)))
    (x (.inl .t)) (w816674 (fun l => x (.inl (.w759487 l))) fun l => x (.inr l))
    (w005253 P Z h (x (.inl .o)) (x (.inl .z)) (fun l => x (.inl (.w759487 l))) fun l => x (.inr l))

theorem w575920 (a b k x β) : split P Z h s (w245155 P Z h s a b k x β) =
    w247965 P Z h s (a.map (fun _ => ()) id) (b.map (·.2) id) k (w816674 x β) (w005253 P Z h a b x β) :=
  rfl

theorem w784270 : Loc (w851062 P Z h s) (w795022 P Z h s) (split P Z h s) := by
  rintro ((_ | _ | _ | l) | ⟨_ | _, v⟩) x₁ x₂ hx
  · exact congrArg (Sum.map (fun _ => ()) id) (hx (.inl .o) rfl)
  · exact congrArg (Sum.map (·.2) id) (hx (.inl .z) rfl)
  · exact hx (.inl .t) rfl
  · exact congrArg₂ (fun (c : Bool) y => if c then H.blank l else y) (hx (.inr l) rfl)
      (hx (.inl (.w759487 l)) rfl)
  · exact Empty.elim v
  rcases v with _ | _ | _ | l
  · exact congrArg Sum.getLeft? (hx (.inl .o) rfl)
  · exact congrArg (fun b : ((P.Z × K') × K) ⊕ Z.Z => b.getLeft?.map (·.1.1))
      (hx (.inl .z) rfl)
  · exact congrArg (fun b : ((P.Z × K') × K) ⊕ Z.Z => b.getLeft?.map (·.1.2))
      (hx (.inl .z) rfl)
  · exact congrArg₂ (fun (c : Bool) (y : H.X l) => if c then some y else none) (hx (.inr l) rfl)
      (hx (.inl (.w759487 l)) rfl)

theorem w803393 : Function.Injective (split P Z h s) := by
  intro x₁ x₂ he
  obtain ⟨a, b, k, x, β, rfl⟩ := w299774 P Z h s x₁
  obtain ⟨a', b', k', x', β', rfl⟩ := w299774 P Z h s x₂
  have e := congrFun he
  have ha : a.map (fun _ => ()) id = a'.map (fun _ => ()) id ∧ a.getLeft? = a'.getLeft? :=
    ⟨e (.inl .o), e (.inr ⟨true, .o⟩)⟩
  have hb : b.map (·.2) id = b'.map (·.2) id ∧
      b.getLeft?.map (·.1.1) = b'.getLeft?.map (·.1.1) ∧
      b.getLeft?.map (·.1.2) = b'.getLeft?.map (·.1.2) :=
    ⟨e (.inl .z), e (.inr ⟨true, .z⟩), e (.inr ⟨true, .t⟩)⟩
  have hl : ∀ l, w816674 x β l = w816674 x' β' l ∧
      (if β l then some (x l) else none) = if β' l then some (x' l) else none :=
    fun l => ⟨e (.inl (.w759487 l)), e (.inr ⟨true, .w759487 l⟩)⟩
  obtain rfl : k = k' := e (.inl .t)
  clear he e
  obtain rfl : a = a' := by rcases a with a | a <;> rcases a' with a' | a' <;> simp_all
  obtain rfl : b = b' := by
    rcases b with ⟨⟨_, _⟩, _⟩ | _ <;> rcases b' with ⟨⟨_, _⟩, _⟩ | _ <;> simp_all
  have w332909 : ∀ l, x l = x' l ∧ β l = β' l := fun l => by
    obtain ⟨h1, h2⟩ := hl l
    clear hl
    simp only [w816674] at h1
    cases hb : β l <;> cases hb' : β' l <;> simp_all
  obtain rfl : x = x' := funext fun l => (w332909 l).1
  obtain rfl : β = β' := funext fun l => (w332909 l).2
  rfl

open Classical in
theorem w920282 (a b k x β) : (w851062 P Z h s).T (w245155 P Z h s a b k x β) =
    if ∀ l, β l = a.isLeft then (P.w263080 K ⊞ Z).T a b k x else 0 :=
  ite_congr rfl (fun _ => rfl) fun _ => rfl

theorem w331349 {a b k x y a' b' k' x'} (hy : ∀ v, y v = some (w651222.v750602 a' b' k' x' v)) :
    w930260.w088085 (X := fun m => (v236714 P h m).X) true (v236714 P h true).T
      (fun p => w247965 P Z h s a b k x y (.inr p)) = P.T a' b' k' x' :=
  (w844210 (i := true) (x := w651222.v750602 a' b' k' x')
    (fun (j : Bool) l hj => by cases j; exacts [Empty.elim l, absurd rfl hj]) hy).trans rfl

theorem w557798 {a b k x y} (hy : ∀ v, y v = none) :
    w930260.w088085 (X := fun m => (v236714 P h m).X) false (v236714 P h false).T
      (fun p => w247965 P Z h s a b k x y (.inr p)) = 1 :=
  (w844210 (i := false) (x := fun l => Empty.elim l)
    (fun (j : Bool) l hj => by cases j; exacts [absurd rfl hj, hy l])
    fun l => Empty.elim l).trans (w013715 _)

theorem w620662 (a b k x y) : (w795022 P Z h s).T (w247965 P Z h s a b k x y) = (w386586 H K ⊞ Z).T a b k x *
    w930260.w088085 (X := fun m => (v236714 P h m).X) a.isLeft (v236714 P h a.isLeft).T
      fun p => w247965 P Z h s a b k x y (.inr p) :=
  rfl

theorem w380544 {a b k x y} (hx : (w795022 P Z h s).T (w247965 P Z h s a b k x y) ≠ 0) :
    (a = .inl () ∧ b = .inl k ∧ x = H.blank ∧
        ∃ a' b' k' x', ∀ v, y v = some (w651222.v750602 a' b' k' x' v)) ∨
      (∃ a' b', a = .inr a' ∧ b = .inr b' ∧ ∀ v, y v = none) := by
  obtain ⟨h1, h2⟩ := mul_ne_zero_iff.mp hx
  rcases a with ⟨⟩ | a <;> rcases b with b | b
  · obtain ⟨rfl, rfl⟩ : b = k ∧ x = H.blank := by by_contra hc; exact h1 (ite_eq_right hc)
    obtain ⟨-, x', hy, -⟩ := w614272 h2
    obtain ⟨a', b', k', x'', rfl⟩ := w651222.w739677 x'
    exact .inl ⟨rfl, rfl, rfl, a', b', k', x'', hy⟩
  · exact absurd rfl h1
  · exact absurd rfl h1
  · exact .inr ⟨a, b, rfl, rfl,
      fun v => (w614272 h2).1 true v fun e => Bool.noConfusion e⟩

theorem w247318 (a b k' k x) :
    split P Z h s (w245155 P Z h s (.inl a) (.inl ((b, k'), k)) k x fun _ => true) =
      w247965 P Z h s (.inl ()) (.inl k) k H.blank fun v => some (w651222.v750602 a b k' x v) := by
  rw [w575920]; congr 1
  all_goals funext v; first | rfl | cases v <;> rfl

theorem w984779 (a b k x) :
    split P Z h s (w245155 P Z h s (.inr a) (.inr b) k x fun _ => false) =
      w247965 P Z h s (.inr a) (.inr b) k x fun _ => none := by
  rw [w575920]; congr 1
  all_goals funext v; first | rfl | cases v <;> rfl

theorem w754550 (x) (hx : (w795022 P Z h s).T x ≠ 0) : (∃ a b k' k y,
    x = split P Z h s (w245155 P Z h s (.inl a) (.inl ((b, k'), k)) k y fun _ => true)) ∨
      ∃ a b k y, x = split P Z h s (w245155 P Z h s (.inr a) (.inr b) k y fun _ => false) := by
  obtain ⟨a, b, k, u, y, rfl⟩ := w143166 P Z h s x
  rcases w380544 P Z h s hx with
    ⟨rfl, rfl, rfl, a', b', k', x', hy⟩ | ⟨a', b', rfl, rfl, hy⟩
  · exact .inl ⟨a', b', k', k, x', by rw [w247318, funext hy]⟩
  · exact .inr ⟨a', b', k, u, by rw [w984779, funext hy]⟩

theorem w330164 (x) (hx : (w851062 P Z h s).T x ≠ 0) :
    (∃ a b k' k y, x = w245155 P Z h s (.inl a) (.inl ((b, k'), k)) k y fun _ => true) ∨
      ∃ a b k y, x = w245155 P Z h s (.inr a) (.inr b) k y fun _ => false := by
  obtain ⟨a, b, k, y, β, rfl⟩ := w299774 P Z h s x
  rw [w920282] at hx
  split_ifs at hx with hβ
  swap; · exact absurd rfl hx
  obtain rfl : β = fun _ => a.isLeft := funext hβ
  rcases a with a | a <;> rcases b with ⟨⟨b, k'⟩, k''⟩ | b
  · obtain rfl : k'' = k := by by_contra hc; exact hx (ite_eq_right hc)
    exact .inl ⟨a, b, k', _, y, rfl⟩
  · exact absurd rfl hx
  · exact absurd rfl hx
  · exact .inr ⟨a, b, k, y, rfl⟩

theorem w610386 (a b k' k x) :
    (w851062 P Z h s).T (w245155 P Z h s (.inl a) (.inl ((b, k'), k)) k x fun _ => true) =
      (w795022 P Z h s).T
        (split P Z h s (w245155 P Z h s (.inl a) (.inl ((b, k'), k)) k x fun _ => true)) := by
  rw [w920282, w247318, w620662]
  simp [w331349 P Z h s (y := fun v => some (w651222.v750602 a b k' x v)) fun _ => rfl, w943200.add]

theorem w364190 (a b k x) :
    (w851062 P Z h s).T (w245155 P Z h s (.inr a) (.inr b) k x fun _ => false) =
      (w795022 P Z h s).T (split P Z h s (w245155 P Z h s (.inr a) (.inr b) k x fun _ => false)) := by
  rw [w920282, w984779, w620662]
  simp [w557798 P Z h s (y := fun _ => none) fun _ => rfl, w943200.add]

theorem w079601 (x) : (w851062 P Z h s).T x = (w795022 P Z h s).T (split P Z h s x) := by
  by_cases hx : (w851062 P Z h s).T x = 0
  · by_contra w713276
    rw [hx] at w713276
    rcases w754550 P Z h s _ (Ne.symm w713276) with ⟨a, b, k', k, y, e⟩ | ⟨a, b, k, y, e⟩ <;>
      obtain rfl := w803393 P Z h s e <;> simp_all [w610386, w364190]
  rcases w330164 P Z h s x hx with ⟨a, b, k', k, y, rfl⟩ | ⟨a, b, k, y, rfl⟩
  exacts [w610386 P Z h s a b k' k y, w364190 P Z h s a b k y]

theorem w851597 (a b k x y) : (w795022 P Z h s).v764731 (w247965 P Z h s a b k x y) =
    (w386586 H K ⊞ Z).w a + ∑ l, H.wt l (x l) + ∑ v, (y v).elim 0 ((P.w895386 h h).wt v) := by
  have : IsEmpty (v236714 P h false).V := ⟨fun v => Empty.elim v⟩
  have w : ∀ m, (v236714 P h m).w579066 = 0 := fun m => by cases m <;> rfl
  refine (w172641 ..).trans ?_
  rw [w, Fintype.sum_sigma, Fintype.sum_bool, Fintype.sum_empty (ι := (v236714 P h false).V),
    zero_add, add_zero]
  exact congrArg (· + _) (w286129 (w386586 H K ⊞ Z) h s a b k x)

theorem w512342 (x) (hx : (w851062 P Z h s).T x ≠ 0) :
    (w851062 P Z h s).v764731 x = (w795022 P Z h s).v764731 (split P Z h s x) := by
  rcases w330164 P Z h s x hx with ⟨a, b, k', k, y, rfl⟩ | ⟨a, b, k, y, rfl⟩
  · have hP : ∑ v, (P.w895386 h h).wt v (w651222.v750602 a b k' y v) = P.w a + ∑ l, H.wt l (y l) :=
      (add_zero _).symm.trans (w286129 P h h a b k' y)
    refine ((w587317 ..).trans (w286129 _ h s _ _ k y)).trans ?_
    rw [w247318, w851597]
    simp [hP, H.w123660, w263080, w386586]
  · refine ((w587317 ..).trans (w286129 _ h s _ _ k y)).trans ?_
    rw [w984779, w851597]
    simp

theorem w764228 : (w851062 P Z h s).w671985 (w795022 P Z h s) ∧ (w795022 P Z h s).w671985 (w851062 P Z h s) :=
  w151074 _ (w784270 P Z h s) (w803393 P Z h s) (w079601 P Z h s)
    (fun x hx => (w754550 P Z h s x hx).elim (fun ⟨_, _, _, _, _, e⟩ => ⟨_, e.symm⟩)
      fun ⟨_, _, _, _, e⟩ => ⟨_, e.symm⟩) (w512342 P Z h s)

end w943200
end w357961.v174784.w142066
