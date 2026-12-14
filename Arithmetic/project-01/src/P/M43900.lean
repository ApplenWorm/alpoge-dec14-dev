module
public import Mathlib.Computability.Partrec
public import Mathlib.Computability.Primrec.List

@[expose] public section

namespace w439130.w611278.w839920
theorem w177784 {α β σ : Type*} [Primcodable α] [Primcodable β]
    [Primcodable σ] {f : α → List β} {g : α → σ} {h : α → σ × β → σ} (hf : Computable f)
    (hg : Computable g) (hh : Computable₂ h) :
    Computable fun a => (f a).foldl (fun s b => h a (s, b)) (g a) := by
  let step : α → List β × σ → List β × σ := fun a p =>
    (p.1.tail, Option.casesOn (motive := fun _ => σ) p.1.head? p.2 fun b => h a (p.2, b))
  have w424931 : Computable₂ step := by
    refine Computable.pair (Primrec.list_tail.to_comp.comp (Computable.fst.comp Computable.snd)) ?_
    exact Computable.option_casesOn
      (Primrec.list_head?.to_comp.comp (Computable.fst.comp Computable.snd))
      (Computable.snd.comp Computable.snd)
      (hh.comp (Computable.fst.comp Computable.fst)
        (Computable.pair (Computable.snd.comp (Computable.snd.comp Computable.fst))
          Computable.snd))
  have hh' : Computable₂ fun (a : α) (q : ℕ × (List β × σ)) => step a q.2 :=
    w424931.comp Computable.fst (Computable.snd.comp Computable.snd)
  have hrec := Computable.nat_rec (Primrec.list_length.to_comp.comp hf) (hf.pair hg) hh'
  refine (Computable.snd.comp hrec).of_eq fun a => ?_
  have key : ∀ (k : ℕ) (x : List β × σ),
      Nat.rec (motive := fun _ => List β × σ) x (fun _ IH => step a IH) k = (step a)^[k] x := by
    intro k x
    induction k with
    | zero => rfl
    | succ k ih => rw [Function.iterate_succ_apply', ← ih]
  have w362322 : ∀ (l : List β) (s : σ),
      (step a)^[l.length] (l, s) = ([], l.foldl (fun s b => h a (s, b)) s) := by
    intro l
    induction l with
    | nil => intro s; rfl
    | cons b l ih => intro s; rw [List.length_cons, Function.iterate_succ_apply]; exact ih _
  change (Nat.rec (motive := fun _ => List β × σ) (f a, g a) (fun _ IH => step a IH)
    (f a).length).2 = _
  rw [key, w362322]

theorem w403439 {α β : Type*} [Primcodable α] [Primcodable β]
    {f : α → List β} {p : α → β → Bool} (hf : Computable f) (hp : Computable₂ p) :
    Computable fun a => (f a).all (p a) := by
  have h := w177784 (h := fun a q => q.1 && p a q.2) hf (Computable.const true)
    (Primrec.and.to_comp.comp (Computable.fst.comp Computable.snd)
      (hp.comp Computable.fst (Computable.snd.comp Computable.snd)))
  refine h.of_eq fun a => ?_
  have key : ∀ (l : List β) (c : Bool),
      l.foldl (fun s b => s && p a b) c = (c && l.all (p a)) := by
    intro l
    induction l with
    | nil => intro c; simp
    | cons b l ih => intro c; simp [ih, Bool.and_assoc]
  exact (key _ true).trans (Bool.true_and _)

theorem w189683 {α β σ : Type*} [Primcodable α] [Primcodable β]
    [Primcodable σ] {f : α → List β} {g : α → β → σ} (hf : Computable f) (hg : Computable₂ g) :
    Computable fun a => (f a).map (g a) := by
  have h := w177784 (h := fun a q => q.1 ++ [g a q.2]) hf (Computable.const [])
    (Primrec.list_concat.to_comp.comp (Computable.fst.comp Computable.snd)
      (hg.comp Computable.fst (Computable.snd.comp Computable.snd)))
  refine h.of_eq fun a => ?_
  have key : ∀ (l : List β) (c : List σ),
      l.foldl (fun s b => s ++ [g a b]) c = c ++ l.map (g a) := by
    intro l
    induction l with
    | nil => intro c; simp
    | cons b l ih => intro c; simp [ih]
  exact (key _ []).trans (List.nil_append _)

theorem w263229 {α : Type*} [Primcodable α] {f : α → List ℕ}
    (hf : Computable f) : Computable fun a => (f a).sum := by
  have h := w177784 (h := fun _ q => q.1 + q.2) hf (Computable.const 0)
    (Primrec.nat_add.to_comp.comp (Computable.fst.comp Computable.snd)
      (Computable.snd.comp Computable.snd))
  refine h.of_eq fun a => ?_
  have key : ∀ (l : List ℕ) (c : ℕ), l.foldl (fun s b => s + b) c = c + l.sum := by
    intro l
    induction l with
    | nil => intro c; simp
    | cons b l ih => intro c; simp [ih, Nat.add_assoc]
  exact (key _ 0).trans (Nat.zero_add _)

theorem w674082 {β γ : Type*} [Primcodable β] [Primcodable γ] [Inhabited β]
    [Inhabited γ] : Primrec₂ (List.zip : List β → List γ → List (β × γ)) := by
  refine (Primrec.list_map (g := fun (p : List β × List γ) (i : ℕ) =>
      (p.1.getD i default, p.2.getD i default)) (Primrec.list_range.comp (Primrec.nat_min.comp
      (Primrec.list_length.comp Primrec.fst) (Primrec.list_length.comp Primrec.snd)))
    (Primrec.pair ((Primrec.list_getD default).comp (Primrec.fst.comp Primrec.fst) Primrec.snd)
      ((Primrec.list_getD default).comp (Primrec.snd.comp Primrec.fst) Primrec.snd))).of_eq
    fun p => ?_
  apply List.ext_getElem
  · simp
  · intro i h₁ h₂
    simp only [List.length_map, List.length_range] at h₁
    simp [List.getElem_zip, lt_min_iff.1 h₁]

theorem w391586 : Computable₂ (fun (a : ℕ) (l : List ℕ) => l.count a) := by
  have w424931 : Computable₂ fun (a : ℕ × List ℕ) (q : ℕ × ℕ) => q.1 + bif q.2 == a.1 then 1 else 0 :=
    Primrec.nat_add.to_comp.comp (Computable.fst.comp Computable.snd)
      (Computable.cond (Primrec.beq.to_comp.comp (Computable.snd.comp Computable.snd)
        (Computable.fst.comp Computable.fst)) (Computable.const 1) (Computable.const 0))
  have h := w177784 Computable.snd (Computable.const 0) w424931
  refine h.of_eq fun a => ?_
  have key : ∀ (l : List ℕ) (c : ℕ),
      l.foldl (fun s b => s + bif b == a.1 then 1 else 0) c = c + l.count a.1 := by
    intro l
    induction l with
    | nil => intro c; simp
    | cons b l ih =>
      intro c
      rw [List.foldl_cons, ih, List.count_cons]
      cases b == a.1
      · simp
      · simp; omega
  exact (key _ 0).trans (Nat.zero_add _)

theorem w670328 (l : List ℕ) :
    decide l.Nodup = l.all fun a => decide (l.count a ≤ 1) := by
  rw [Bool.eq_iff_iff, decide_eq_true_iff, List.all_eq_true, List.nodup_iff_count_le_one]
  simp only [decide_eq_true_iff]
  refine ⟨fun h a _ => h a, fun h a => ?_⟩
  by_cases ha : a ∈ l
  · exact h a ha
  · rw [List.count_eq_zero_of_not_mem ha]; omega

theorem w750398 : Computable fun l : List ℕ => decide l.Nodup := by
  have hp : Computable₂ fun (l : List ℕ) (a : ℕ) => decide (l.count a ≤ 1) :=
    (Primrec.nat_le.decide.to_comp).comp (w391586.comp Computable.snd
      Computable.fst) (Computable.const 1)
  exact (w403439 Computable.id hp).of_eq fun l => (w670328 l).symm



theorem w049162 {α : Type*} (P Q : Primcodable α)
    (h : ∀ a, @Encodable.encode α P.toEncodable a = @Encodable.encode α Q.toEncodable a) :
    @Primrec α α P Q id := by
  have w759487 := @Primrec.id α P
  unfold Primrec at w759487 ⊢
  refine w759487.of_eq fun n => ?_
  cases @Encodable.decode α P.toEncodable n with
  | none => rfl
  | some a => exact congrArg Nat.succ (h a)

theorem w665087 {α β : Type*} [Denumerable α] [Denumerable β] :
    @Primrec (α × β) α (Primcodable.ofDenumerable _) (Primcodable.ofDenumerable _) Prod.fst := by
  unfold Primrec
  refine (Nat.Primrec.succ.comp Nat.Primrec.left).of_eq fun n => ?_
  simp [Denumerable.decode_eq_ofNat]

theorem w681641 {α β : Type*} [Denumerable α] [Denumerable β] :
    @Primrec (α × β) β (Primcodable.ofDenumerable _) (Primcodable.ofDenumerable _) Prod.snd := by
  unfold Primrec
  refine (Nat.Primrec.succ.comp Nat.Primrec.right).of_eq fun n => ?_
  simp [Denumerable.decode_eq_ofNat]

theorem w588433 : Primrec Int.natAbs := by
  refine (Primrec.nat_div.comp (Primrec.succ.comp Primrec.encode) (Primrec.const 2)).of_eq
    fun z => ?_
  have he : Encodable.encode z = Equiv.natSumNatEquivNat (Equiv.intEquivNatSumNat z) := rfl
  rw [he]
  rcases z with n | n
  · simp only [Equiv.intEquivNatSumNat, Equiv.coe_fn_mk, Equiv.natSumNatEquivNat_apply,
      Sum.elim_inl]
    change (2 * n + 1) / 2 = n
    omega
  · simp only [Equiv.intEquivNatSumNat, Equiv.coe_fn_mk, Equiv.natSumNatEquivNat_apply,
      Sum.elim_inr]
    change (2 * n + 1 + 1) / 2 = n + 1
    omega

theorem w324587 {α : Type*} [Primcodable α] {f g : α → Bool} (hf : Computable f)
    (hg : Computable g) : Computable fun a => f a && g a :=
  Primrec.and.to_comp.comp hf hg

end w439130.w611278.w839920
