import P.M74189
noncomputable section
namespace w439130.w618655.w390977
open MvPolynomial V.w052580 w824234 Encodable
open scoped Classical

variable {α β : Type} [Primcodable α] [Primcodable β]

theorem w926459 {R S : α → (ℕ → ℂ) → Prop} (h : v750849 R) (e : ∀ a x, S a x ↔ R a x) : v750849 S := by
  obtain ⟨E, hE, h⟩ := h
  exact ⟨E, hE, fun a x => (e a x).trans (h a x)⟩

theorem w649538 {R S : α → (ℕ → ℂ) → Prop} (h : v310521 R) (e : ∀ a x, S a x ↔ R a x) :
    v310521 S :=
  ⟨w926459 h.1 e, w926459 h.2 fun a x => not_congr (e a x)⟩

theorem w087431 {φ ψ : α → (ℕ → ℂ) → ℂ} (h : v425721 φ) (e : ∀ a x, ψ a x = φ a x) : v425721 ψ := by
  have : ψ = φ := funext fun a => funext fun x => e a x
  rw [this]
  exact h

theorem w826512 (C : w618655.v794786) {R : α → (ℕ → ℂ) → Prop} (h : v750849 R) : v310521 R :=
  ⟨h, C α R h⟩

theorem w870796 (T : v483322) {R : β → (ℕ → ℂ) → Prop} {S : α → (ℕ → ℂ) → Prop} (h : v750849 R) {f : α → β}
    {v : α × ℕ → ℕ} (hf : Computable f) (w573381 : Computable v)
    (e : ∀ a x, S a x ↔ R (f a) fun i => x (v (a, i))) : v750849 S :=
  w926459 (T.w773799.comp h hf w573381) e

@[simp] theorem w610320 (x y : ℕ → ℂ) (i : ℕ) : w392675 x y (2 * i) = x i := by
  simp [w392675]

@[simp] theorem w329752 (x y : ℕ → ℂ) (i : ℕ) : w392675 x y (2 * i + 1) = y i := by
  have : (2 * i + 1) / 2 = i := by omega
  simp [w392675, this, Nat.add_mod]

@[simp] theorem w799422 (x y : ℕ → ℂ) : w392675 x y 0 = x 0 := w610320 x y 0

@[simp] theorem w231015 (x y : ℕ → ℂ) : w392675 x y 1 = y 0 := w329752 x y 0

theorem w874091 (w : ℕ → ℂ) : w392675 (fun i => w (2 * i)) (fun i => w (2 * i + 1)) = w := by
  funext i
  rcases Nat.even_or_odd' i with ⟨k, rfl | rfl⟩ <;> simp

theorem w393185 {P : ℂ → Prop} : (∃ τ, P τ) ↔ ∃ y : ℕ → ℂ, P (y 0) :=
  ⟨fun ⟨τ, h⟩ => ⟨fun _ => τ, h⟩, fun ⟨y, h⟩ => ⟨y 0, h⟩⟩

theorem w871941 (T : v483322) {R : α → (ℕ → ℂ) → Prop} (h : v750849 R) :
    v750849 fun a x => ∃ y, R a (w392675 x y) :=
  T.w773799.ex (R := fun a x y => R a (w392675 x y)) (w926459 h fun a z => by rw [w874091])

theorem w646146 : v750849 fun (E : List v107705) x => v922859 E x := ⟨id, Computable.id, fun _ _ => Iff.rfl⟩

theorem v087576 (T : v483322) : v425721 fun (_ : α) (_ : ℕ → ℂ) => (0 : ℂ) :=
  w087431 (T.term.int (f := fun _ => (0 : ℤ)) (Computable.const 0)) fun _ _ => by simp

theorem w935030 (T : v483322) : v425721 fun (_ : α) (_ : ℕ → ℂ) => (1 : ℂ) :=
  w087431 (T.term.int (f := fun _ => (1 : ℤ)) (Computable.const 1)) fun _ _ => by simp

theorem w073474 (T : v483322) {n : α → ℕ} (hn : Computable n) : v425721 fun a (_ : ℕ → ℂ) => (n a : ℂ) :=
  w087431 (T.term.sum (β := ℕ) (φ := fun _ _ => (1 : ℂ)) (l := fun a => List.range (n a)) (w935030 T)
    (Primrec.list_range.to_comp.comp hn)) fun a _ => by simp

theorem w723788 (T : v483322) {φ : α → (ℕ → ℂ) → ℂ} (h : v425721 φ) : v425721 fun a x => (φ a x)⁻¹ :=
  w087431 (T.term.div (w935030 T) h) fun _ _ => by simp

theorem w146825 (T : v483322) {φ : α → (ℕ → ℂ) → ℂ} (h : v425721 φ) : v310521 fun a x => φ a x = 0 :=
  T.term.eq h (v087576 T)

theorem w241110 (T : v483322) {φ ψ : α → (ℕ → ℂ) → ℂ} (h : v425721 φ) (h' : v425721 ψ) :
    v310521 fun a x => φ a x ≠ ψ a x :=
  T.term.not (T.term.eq h h')

theorem w083935 (T : v483322) {R : α × ℕ → (ℕ → ℂ) → Prop} {n : α → ℕ} (h : v310521 R) (hn : Computable n) :
    v310521 fun a x => ∀ i ≤ n a, R (a, i) x :=
  w649538 (T.term.below h (Computable.succ.comp hn)).1 fun a x => by
    simp only [Nat.lt_succ_iff]

@[simp] theorem w926605 {R : Type} (a : R) (x : ℕ → R) : v189870 a x 0 = a := rfl

@[simp] theorem w153743 {R : Type} (a : R) (x : ℕ → R) (i : ℕ) : v189870 a x (i + 1) = x i := rfl

theorem w186138 {R : Type} (a : R) (x : ℕ → R) (k : ℕ) : v189870 a x k = if k = 0 then a else x (k - 1) := by
  cases k <;> simp [v189870]

theorem w443488 : PrimrecPred fun k : ℕ => k = 0 := Primrec.eq.comp Primrec.id (Primrec.const 0)

theorem w089027 (T : v483322) : v425721 fun (k : ℕ) x => v189870 1 x k :=
  w087431 (T.term.ite w443488.computablePred (w935030 T)
    (T.term.var (Primrec.nat_sub.comp Primrec.id (Primrec.const 1)).to_comp)) fun k x => w186138 1 x k

theorem w129325 (T : v483322) : v425721 fun (p : ℕ × ℕ) x => w618655.v036057 p.1 x p.2 :=
  w087431 (T.term.ite (b := fun p : ℕ × ℕ => p.2 < 2 * p.1)
    (Primrec.nat_lt.comp Primrec.snd (Primrec.nat_mul.comp (Primrec.const 2) Primrec.fst)).computablePred
    (T.term.var Computable.snd) (v087576 T)) fun _ _ => rfl

theorem w614089 (T : v483322) : v425721 fun (p : ℕ × ℕ) x => v189870 1 (w618655.v036057 p.1 x) p.2 :=
  w087431 (T.term.ite (b := fun p : ℕ × ℕ => p.2 = 0) (w443488.comp Primrec.snd).computablePred
    (w935030 T) (T.term.comp (w129325 T) (f := fun p : ℕ × ℕ => (p.1, p.2 - 1))
      (v := fun q : (ℕ × ℕ) × ℕ => q.2)
      (Primrec.pair Primrec.fst (Primrec.nat_sub.comp Primrec.snd (Primrec.const 1))).to_comp Computable.snd))
    fun p _ => w186138 1 _ p.2

def w634149 (N : ℕ) : List v107705 := (List.range (N + 1)).filterMap (decode₂ v107705)

theorem w132881 {N : ℕ} {q : v107705} : q ∈ w634149 N ↔ encode q ≤ N := by
  rw [w634149, List.mem_filterMap]
  constructor
  · rintro ⟨i, hi, h⟩
    rw [← Option.mem_def, mem_decode₂] at h
    rw [h]
    exact Nat.lt_succ_iff.1 (List.mem_range.1 hi)
  · intro h
    exact ⟨encode q, List.mem_range.2 (Nat.lt_succ_of_le h), Option.mem_def.1 (mem_decode₂.2 rfl)⟩

theorem w195647 : Computable w634149 :=
  (Primrec.listFilterMap (Primrec.list_range.comp Primrec.succ) (Primrec.decode₂.comp Primrec.snd).to₂).to_comp

theorem w471170 (T : v483322) {N : α → ℕ} (hN : Computable N) {y : α → (ℕ → ℂ) → ℂ}
    {z : α × ℕ → (ℕ → ℂ) → ℂ} (hy : v425721 y) (hz : v425721 z) :
    v310521 fun a x => w618655.v692232 (N a) (y a x) fun u => z (a, u) x := by
  have hy' : v425721 fun (b : (α × ℕ) × v107705) x => y b.1.1 x :=
    T.term.comp hy (f := fun b : (α × ℕ) × v107705 => b.1.1) (v := fun p : ((α × ℕ) × v107705) × ℕ => p.2)
      (Computable.fst.comp Computable.fst) Computable.snd
  have hl : v425721 fun (b : (α × ℕ) × v107705) x => ((b.1.2 + 1 : ℕ) : ℂ) * y b.1.1 x :=
    T.term.mul (w073474 T (n := fun b : (α × ℕ) × v107705 => b.1.2 + 1)
      (Computable.succ.comp (Computable.snd.comp Computable.fst))) hy'
  have hz' : v425721 fun (q : ((α × ℕ) × v107705) × ℕ) x => z (q.1.1.1, q.2) x :=
    T.term.comp hz (f := fun q : ((α × ℕ) × v107705) × ℕ => (q.1.1.1, q.2))
      (v := fun p : (((α × ℕ) × v107705) × ℕ) × ℕ => p.2)
      (Computable.pair (Computable.fst.comp (Computable.fst.comp Computable.fst)) Computable.snd) Computable.snd
  have hc : v425721 fun (q : ((α × ℕ) × v107705) × ℕ) x => v189870 (y q.1.1.1 x)⁻¹ (fun u => z (q.1.1.1, u) x) q.2 :=
    T.term.cons (φ := fun (b : (α × ℕ) × v107705) x => (y b.1.1 x)⁻¹)
      (ψ := fun (q : ((α × ℕ) × v107705) × ℕ) x => z (q.1.1.1, q.2) x) (w723788 T hy') hz'
  have hr : v425721 fun (b : (α × ℕ) × v107705) x => b.2.val (v189870 (y b.1.1 x)⁻¹ fun u => z (b.1.1, u) x) :=
    T.term.val (c := fun b : (α × ℕ) × v107705 => b.2) Computable.snd hc
  have hq := (T.term.w559768 (l := fun a' : α × ℕ => w634149 (N a'.1)) (T.term.eq hl hr)
    (w195647.comp (hN.comp Computable.fst))).2
  have hm := (T.term.below hq (n := fun a => N a + 1) (Computable.succ.comp hN)).2
  refine w649538 hm fun a x => ?_
  simp only [w618655.v692232, Nat.lt_succ_iff, w132881]

end w439130.w618655.w390977
