import P.M63426

set_option autoImplicit false
noncomputable section
namespace w419881.w383129
open MvPolynomial
def w875373 (φ : w387038) : w387038 := .w876644 id (fun _ i => 2 * i + 1) .id (Primrec.succ.comp (Primrec.nat_mul.comp (.const 2) .snd)).to₂ φ
theorem w436144 (K : Type) [Field K] (φ : w387038) (n : ℕ) (e e' : ℕ → K) : (w875373 φ).v795985 K n (w281353 e e') ↔ φ.v795985 K n e' := by
  show φ.v795985 K n (fun i => w281353 e e' (2 * i + 1)) ↔ _
  rw [show (fun i => w281353 e e' (2 * i + 1)) = e' from _root_.funext fun i => by rw [w281353, if_neg (by omega), show (2 * i + 1) / 2 = i by omega]]
def w236842 (φ : w387038) : w387038 := .not (.ex (w875373 (.all (.not φ))))
theorem w334719 (K : Type) [Field K] (φ : w387038) (k W : ℕ) (e : ℕ → K) : (w236842 φ).v795985 K (Nat.pair k W) e ↔ ∀ e', ∃ w < W, φ.v795985 K (Nat.pair k w) e' := by
  show (¬ ∃ e', (w875373 (.all (.not φ))).v795985 K _ (w281353 e e')) ↔ _
  simp only [w436144]
  simp [w387038.v795985]
theorem w055168 (w745872 : w753096) (φ : w387038) (n : ℕ) (K : Type) [Field K] [IsAlgClosed K] [CharZero K] : φ.v795985 K n 0 ↔ φ.v795985 ℂ n 0 := by
  obtain ⟨T, h⟩ := w745872 φ n
  simp only [h K, h ℂ, aeval_zero, eq_intCast, ne_eq, Int.cast_eq_zero]
theorem w496045 (j : ℕ) : v558972 (w208684.w492572 w901829) j = j := (Nat.succ_iterate 0 j).trans (zero_add j)

theorem w947153 : w656784 := by
  rintro w877478 w745872 w115587 rep w397363 abs P ⟨φ, hφ⟩ tot
  have : ∀ s, Nonempty (w901829 s) := fun s => by cases s <;> infer_instance
  let w757149 : ℕ → ℕ → Prop := fun k B => ∀ W < B, ¬ (w236842 φ).v795985 ℂ (Nat.pair k W) 0
  have w714283 := w208684.w193074.hd (w901829 := w901829) [.n, .n] .n
  have w144969 := (w208684.w193074.hd (w901829 := w901829) [.n] .n).w344057 .n
  have w370229 := ((w208684.w193074.hd (w901829 := w901829) [] .n).w344057 .n).w344057 .n
  have F := ((w208684.w418122.w072722 w757149 w370229 w144969).and ((w208684.w418122.w072722 (· < ·) w714283 w144969).and (w208684.w418122.w072722 ((w236842 φ).v795985 ℂ) (w208684.w193074.ap (c := .n) Nat.pair w370229 w714283) (w208684.w193074.w130284 _ .e 0)))).not.all.all.all
  have E : w208684.w820043 fun M : w558391 => ∀ x B W, ¬ (M.w072722 (a := .n) (b := .n) w757149 x B ∧ M.w072722 (a := .n) (b := .n) (· < ·) W B ∧
      M.w072722 (a := .n) (b := .e) ((w236842 φ).v795985 ℂ) (M.ap (a := .n) (b := .n) (c := .n) Nat.pair x W) (M.w130284 (a := .e) 0)) := ⟨_, F, fun x B W h => h.1 W h.2.1 h.2.2, fun _ h => h⟩
  obtain ⟨G, g, hG⟩ := w877478 w758987 w901829 .n (0 : ℕ) (fun a _ : ℕ => a + 1) (· < ·) w757149 (((E.v873474 (rep.1 _ Primrec₂.natPair)).v873474 (w397363.v873474 (abs (w236842 φ)))).mono (by
    rintro M ⟨⟨a, b⟩, ⟨⟨K, w104601, c1, c2⟩, -⟩, d⟩ k B h u
    obtain ⟨W, hW⟩ := w115587 (w875373 φ) (Nat.pair k) 0 fun e => (tot k e).imp fun w v => (w436144 ℂ φ _ 0 e).2 ((hφ (k, w) e).1 v)
    refine a (v558972 M k) B (v558972 M (W + 1)) ⟨u, h _, ?_⟩
    rw [b, d K w104601, w334719, ← w334719 _ φ k _ 0, w055168 w745872, w334719]
    exact fun e => (hW e).imp fun w v => ⟨Nat.lt_succ_of_le v.1, (w436144 ℂ φ _ 0 e).1 v.2⟩))
  refine ⟨G, g, fun k e => by_contra fun n => hG k (G k + 1) (fun j h => (congrArg (fun x : ℕ => x < G k + 1) (w496045 j)).mpr (Nat.lt_succ_of_le h)) ((congrArg (w757149 · (G k + 1)) (w496045 k)).mpr fun W h v => n ?_)⟩
  obtain ⟨w, w247127, w187560⟩ := (w334719 ℂ φ k W 0).1 v e
  exact ⟨w, by omega, (hφ (k, w) e).2 w187560⟩
end w419881.w383129
