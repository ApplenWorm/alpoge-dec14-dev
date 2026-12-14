import P.M33554

noncomputable section

namespace w439130.w618655.w201844

open V.w052580 w824234

variable {α β : Type} [Primcodable α] [Primcodable β]

theorem w137021 {R S : α → (ℕ → ℂ) → Prop} (h : v750849 R) (e : ∀ a x, S a x ↔ R a x) :
    v750849 S := by
  obtain ⟨E, hE, h⟩ := h
  exact ⟨E, hE, fun a x => (e a x).trans (h a x)⟩

theorem w722170 {R S : α → (ℕ → ℂ) → Prop} (h : v310521 R) (e : ∀ a x, S a x ↔ R a x) :
    v310521 S :=
  ⟨w137021 h.1 e, w137021 h.2 fun a x => not_congr (e a x)⟩

theorem w510315 {φ ψ : α → (ℕ → ℂ) → ℂ} (h : v425721 φ) (e : ∀ a x, ψ a x = φ a x) : v425721 ψ := by
  rwa [show ψ = φ from funext fun a => funext fun x => e a x]

theorem w174715 (T : v483322) {R : β → (ℕ → ℂ) → Prop} (h : v310521 R) {f : α → β}
    (hf : Computable f) {v : α × ℕ → ℕ} (w573381 : Computable v) :
    v310521 fun a x => R (f a) fun i => x (v (a, i)) :=
  ⟨T.w773799.comp h.1 hf w573381, T.w773799.comp h.2 hf w573381⟩

theorem v665726 (T : v483322) {φ : α → (ℕ → ℂ) → ℂ} (h : v425721 φ) : v310521 fun a x => φ a x = 0 :=
  w722170 (T.term.eq h (T.term.int (f := fun _ : α => (0 : ℤ)) (Computable.const 0)))
    fun a x => by simp

theorem w719949 (T : v483322) {c : α → v107705} (hc : Computable c) : v425721 fun a x => (c a).val x :=
  T.term.val (φ := fun p x => x p.2) hc (T.term.var Computable.snd)

theorem w727303 (T : v483322) {c : α → v107705} (hc : Computable c) :
    v425721 fun a (z : ℕ → ℂ) => (c a).val fun i => z (i + 1) :=
  T.term.val (φ := fun p z => z (p.2 + 1)) hc (T.term.var (Computable.succ.comp Computable.snd))

@[reducible] def w231743 (q : List v107705 × v107705) (x : ℕ → ℂ) : Prop := (∀ c ∈ q.1, c.val x = 0) ∧ q.2.val x ≠ 0

theorem w273251 (T : v483322) : v310521 fun (q : List v107705 × v107705) x => w231743 q x := by
  have h0 : v310521 fun (p : (List v107705 × v107705) × v107705) x => p.2.val x = 0 :=
    v665726 T (w719949 T Computable.snd)
  have h1 := (T.term.w559768 h0 (l := fun q : List v107705 × v107705 => q.1) Computable.fst).1
  have h2 := T.term.not (v665726 T (w719949 T (c := fun q : List v107705 × v107705 => q.2) Computable.snd))
  exact w722170 (T.term.and h1 h2) fun q x => Iff.rfl

abbrev w293591 : Type := List v107705 × List v107705 × List v107705 × v107705 × ℕ

abbrev v426013 : Type := List v107705 × v107705

abbrev v692232 : Type := List w293591 × List v426013

theorem w868460 : Computable fun p : w293591 => p.1 := Computable.fst
theorem w644704 : Computable fun p : w293591 => p.2.1 := Computable.fst.comp Computable.snd
theorem w807878 : Computable fun p : w293591 => p.2.2.1 := Computable.fst.comp (Computable.snd.comp Computable.snd)
theorem w587610 : Computable fun p : w293591 => p.2.2.2.1 :=
  Computable.fst.comp (Computable.snd.comp (Computable.snd.comp Computable.snd))
theorem w972421 : Computable fun p : w293591 => p.2.2.2.2 :=
  Computable.snd.comp (Computable.snd.comp (Computable.snd.comp Computable.snd))

def v375591 (p : w293591) (z : ℕ → ℂ) : ℂ := p.2.2.2.1.val (fun i => z (i + 1)) * z 0 ^ (p.2.2.2.2 + 1) +
  ((List.range (p.2.2.2.2 + 1)).map fun i => (p.2.1.getD i []).val (fun i => z (i + 1)) * z 0 ^ i).sum

def w380327 (p : w293591) (z : ℕ → ℂ) : ℕ → ℂ :=
  w392675 (fun i => z (i + 1)) fun j => (p.2.2.1.getD j []).val z / p.2.2.2.1.val fun i => z (i + 1)

@[reducible] def w839332 (E : α → List v107705) (q : α × w293591) (z : ℕ → ℂ) : Prop :=
  w231743 (q.2.1, q.2.2.2.2.1) (fun i => z (i + 1)) ∧ v375591 q.2 z = 0 ∧ ∃ c ∈ E q.1, c.val (w380327 q.2 z) ≠ 0

theorem w615124 (T : v483322) : v425721 fun (p : w293591) z => v375591 p z := by
  have hθ : v425721 fun (_ : w293591) (z : ℕ → ℂ) => z 0 := T.term.var (f := fun _ => 0) (Computable.const 0)
  have w425588 : v425721 fun (_ : w293591 × ℕ) (z : ℕ → ℂ) => z 0 := T.term.var (f := fun _ => 0) (Computable.const 0)
  have hs : v425721 fun (pi : w293591 × ℕ) (z : ℕ → ℂ) =>
      (pi.1.2.1.getD pi.2 []).val (fun i => z (i + 1)) * z 0 ^ pi.2 :=
    T.term.mul (w727303 T ((Primrec.list_getD []).to_comp.comp (w644704.comp Computable.fst) Computable.snd))
      (T.term.pow w425588 Computable.snd)
  have hsum := T.term.sum hs (l := fun p : w293591 => List.range (p.2.2.2.2 + 1))
    (Primrec.list_range.to_comp.comp (Computable.succ.comp w972421))
  exact T.term.add (T.term.mul (w727303 T w587610) (T.term.pow hθ (Computable.succ.comp w972421))) hsum

theorem w009832 (T : v483322) : v425721 fun (pj : w293591 × ℕ) z => w380327 pj.1 z pj.2 := by
  have hb : ComputablePred fun pj : w293591 × ℕ => pj.2 % 2 = 0 :=
    (PrimrecRel.comp Primrec.eq (Primrec.nat_mod.comp Primrec.snd (Primrec.const 2))
      (Primrec.const 0)).computablePred
  have hA : v425721 fun (pj : w293591 × ℕ) (z : ℕ → ℂ) => z (pj.2 / 2 + 1) :=
    T.term.var (Computable.succ.comp (Primrec.nat_div.to_comp.comp Computable.snd (Computable.const 2)))
  have hB : v425721 fun (pj : w293591 × ℕ) (z : ℕ → ℂ) =>
      (pj.1.2.2.1.getD (pj.2 / 2) []).val z / pj.1.2.2.2.1.val fun i => z (i + 1) :=
    T.term.div (w719949 T ((Primrec.list_getD []).to_comp.comp (w807878.comp Computable.fst)
      (Primrec.nat_div.to_comp.comp Computable.snd (Computable.const 2)))) (w727303 T (w587610.comp Computable.fst))
  exact w510315 (T.term.ite hb hA hB) fun pj z => rfl

theorem w057398 (T : v483322) {E : α → List v107705} (hE : Computable E) :
    v750849 fun (q : α × w293591) z => w839332 E q z := by
  have h1 : v750849 fun (q : α × w293591) (z : ℕ → ℂ) => w231743 (q.2.1, q.2.2.2.2.1) fun i => z (i + 1) :=
    T.w773799.comp (w273251 T).1 (f := fun q : α × w293591 => (q.2.1, q.2.2.2.2.1))
      ((w868460.comp Computable.snd).pair (w587610.comp Computable.snd))
      (v := fun w168633 : (α × w293591) × ℕ => w168633.2 + 1) (Computable.succ.comp Computable.snd)
  have h2 : v750849 fun (q : α × w293591) (z : ℕ → ℂ) => v375591 q.2 z = 0 :=
    (v665726 T (T.term.comp (w615124 T) (f := fun q : α × w293591 => q.2) Computable.snd
      (v := fun w168633 : (α × w293591) × ℕ => w168633.2) Computable.snd)).1
  have w573381 : v425721 fun (qc : (α × w293591) × v107705) (z : ℕ → ℂ) => qc.2.val (w380327 qc.1.2 z) :=
    T.term.val (c := fun qc : (α × w293591) × v107705 => qc.2) Computable.snd
      (φ := fun (w688632 : ((α × w293591) × v107705) × ℕ) z => w380327 w688632.1.1.2 z w688632.2)
      (T.term.comp (w009832 T) (f := fun w688632 : ((α × w293591) × v107705) × ℕ => (w688632.1.1.2, w688632.2))
        ((Computable.snd.comp (Computable.fst.comp Computable.fst)).pair Computable.snd)
        (v := fun p : (((α × w293591) × v107705) × ℕ) × ℕ => p.2) Computable.snd)
  have h3 : v750849 fun (q : α × w293591) (z : ℕ → ℂ) => ∃ c ∈ E q.1, c.val (w380327 q.2 z) ≠ 0 :=
    T.w773799.any (R := fun (qc : (α × w293591) × v107705) z => qc.2.val (w380327 qc.1.2 z) ≠ 0)
      (T.term.not (v665726 T w573381)).1 (hE.comp Computable.fst)
  exact w137021 (T.w773799.and h1 (T.w773799.and h2 h3)) fun q z => Iff.rfl

theorem w158991 (z : ℕ → ℂ) : v189870 (z 0) (fun i => z (i + 1)) = z := funext fun i => by cases i <;> rfl

theorem w396464 (g : ℕ → ℂ) (m : ℕ) : ((List.range m).map g).sum = ∑ i ∈ Finset.range m, g i := by
  induction m with
  | zero => simp
  | succ m ih => rw [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ]; simp

open Polynomial in
theorem w915478 (d : ℂ) (hd : d ≠ 0) (w : ℕ → ℂ) (n : ℕ) :
    ∃ θ : ℂ, d * θ ^ (n + 1) + ((List.range (n + 1)).map fun i => w i * θ ^ i).sum = 0 := by
  let f : ℂ[X] := C d * X ^ (n + 1) + ∑ i : Fin (n + 1), C (w i) * X ^ (i : ℕ)
  have h1 : (C d * X ^ (n + 1)).degree = ((n + 1 : ℕ) : WithBot ℕ) := degree_C_mul_X_pow _ hd
  have h2 : (∑ i : Fin (n + 1), C (w i) * X ^ (i : ℕ)).degree < (C d * X ^ (n + 1)).degree := by
    rw [h1]; exact degree_sum_fin_lt (fun i : Fin (n + 1) => w i)
  have w795580 : 0 < f.degree := by
    change 0 < (C d * X ^ (n + 1) + ∑ i : Fin (n + 1), C (w i) * X ^ (i : ℕ)).degree
    rw [degree_add_eq_left_of_degree_lt h2, h1]
    exact_mod_cast Nat.succ_pos n
  obtain ⟨θ, hθ⟩ := Complex.exists_root w795580
  refine ⟨θ, ?_⟩
  have h := hθ.eq_zero
  simp only [f, eval_add, eval_mul, eval_C, eval_pow, eval_X, eval_finsetSum] at h
  rw [w396464, ← h, Fin.sum_univ_eq_sum_range (fun i => w i * θ ^ i)]

end w439130.w618655.w201844
