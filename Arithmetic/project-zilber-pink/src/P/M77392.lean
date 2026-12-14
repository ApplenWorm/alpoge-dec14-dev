import P.M25418
import P.M90223

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace w399838.K
open MvPolynomial w060607 P
variable {R d i j k l : ℕ} {s : Sc} {K α σ : Type} [Field K] [v405338 K α]
theorem v527420 (x : ℕ) : 9 * x ≤ ack 5 x := by
  have := @Nat.lt_two_pow_self x
  refine le_trans ?_ ((ack_succ_right_le_ack_succ_left 3 _).trans (ack_succ_right_le_ack_succ_left 4 x))
  rw [ack_three, add_assoc, add_assoc, pow_add]; omega
def w407511 (b : w524132 R) : Sc := ⟨(ack 5)^[2], R, (ack_mono_right 5).iterate 2,
  fun x b => ((v940888 1 b).le x b).trans (ack_mono_right 5 (lt_ack_right 5 x).le), b⟩
instance {b : w524132 R} : w219439 (w407511 b) R 0 := ⟨le_rfl⟩
theorem w102175 (b : w524132 R) (j : ℕ) (h : j ≤ 9999 := by omega) : (w407511 b).v836415 j ≤ A 1 R := by
  have e : ∀ r c, ack 6 (r + c) = (ack 5)^[c] (ack 6 r) := fun r c => by
    induction c with
    | zero => rfl
    | succ c t => rw [Function.iterate_succ_apply', ← t, ← add_assoc, ack_succ_succ]
  have : 65536 ≤ R := b
  obtain ⟨r, rfl⟩ : ∃ r, R = r + 2 * j := ⟨R - 2 * j, by omega⟩
  exact ((congrFun (Function.iterate_mul _ 2 j) _).ge.trans ((ack_mono_right 5).iterate _
    ((show r + 2 * j ≤ 9 * r by omega).trans ((v527420 r).trans (ack_le_ack (by omega) le_rfl))))).trans_eq (e r _).symm
theorem w787958 [CharZero K] {T : w385834 K} (ρ : ∀ w, w419881.w287700 (T.r w)) (c : ∀ w w', w419881.Core (T.r w) (T.r w')) (b : w524132 R) : w439279 T (w407511 b) :=
  ⟨fun _ β _ _ R o p q _ _ _ _ h => have : 65536 ≤ R := o
    w419881.w870597 ρ c (by omega) p q (w318824 h ((w419881.w341392 4 _ R).trans (ack_mono_right 5
      ((show R + (7 * v811181 K β + 14) ≤ 9 * R by omega).trans (v527420 R)))))⟩
instance {b : w524132 R} : w439279 w864701 (w407511 b) := w787958 (T := w864701) (fun _ => w419881.w647967) (fun _ _ => w419881.w340283) b
instance {b : w524132 R} : w439279 w309952 (w407511 b) := w787958 (T := w309952) (fun _ => v783589.w655900) (fun _ _ => w007812.v537254) b
instance {b : w524132 R} : w439279 w884241 (w407511 b) := w787958 (T := w884241) (fun w : {O : ValuationSubring ℂ // O ≠ ⊤} => w503246.w072722 (v := w.1.valuation))
  (fun w w' : {O : ValuationSubring ℂ // O ≠ ⊤} => w503246.v537254 (w503246.w408590 w.2) (w503246.w408590 w'.2)) b
theorem w294069 (b : w524132 R) (n : ℕ) [h : w219439 (w407511 b) n j] (l : j ≤ 9999 := by first | decide | omega) : n ≤ A 1 R := h.le.trans (w102175 b j l)
theorem w078961 (b : w524132 R) {T : w385834 K} {S : T.W → α → Prop} [h : w673381 T (w407511 b) S j] (l : j ≤ 9999 := by first | decide | omega) :
    w108942 T (A 1 R) S := w377051 h.h (w102175 b j l)
theorem w272860 {φ : α × K → K} (h : w704041 K R φ) {a : α} {z : K} (e : φ (a, z) = 0) (n : ∃ t, φ (a, t) ≠ 0) : w816339 K R a z := fun _ =>
  (h ()).imp fun _ p => ⟨p.1, (p.2 _).symm.trans e, n.imp fun _ u v => u ((p.2 _).trans v)⟩

variable [Fintype σ] [DecidableEq σ]
abbrev w463224 (σ : Type) (d : ℕ) := σ → Fin (d + 1)
def w097175 (m : w463224 σ d) : σ →₀ ℕ := Finsupp.equivFunOnFinite.symm fun i => m i
theorem w465212 : Function.Injective (w097175 : w463224 σ d → _) := fun _ _ h => funext fun i => Fin.ext (DFunLike.congr_fun h i)
def w855738 (c : w463224 σ d → K) : MvPolynomial σ K := ∑ m, monomial (w097175 m) (c m)
theorem w759373 (x : σ → K) (c : w463224 σ d → K) : eval x (w855738 c) = ∑ m, c m * ∏ i, x i ^ (m i).1 := by
  simp [w855738, w097175, eval_monomial, Finsupp.prod_fintype]
theorem w873893 (c : w463224 σ d → K) (m) : (w855738 c).coeff (w097175 m) = c m := by simp [w855738, coeff_sum, coeff_monomial, w465212.eq_iff]
theorem w137568 (c : w463224 σ d → K) {μ} (h : μ ∉ Set.range (w097175 : w463224 σ d → _)) : (w855738 c).coeff μ = 0 :=
  (coeff_sum _ _ _).trans (Finset.sum_eq_zero fun m _ => (coeff_monomial _ _ _).trans (if_neg fun e => h ⟨m, e⟩))
theorem w063568 {P : MvPolynomial σ K} (h : P.totalDegree ≤ d) : w855738 (fun m : w463224 σ d => P.coeff (w097175 m)) = P := MvPolynomial.ext _ _ fun μ => by
  by_cases q : μ ∈ Set.range (w097175 : w463224 σ d → _)
  · obtain ⟨m, rfl⟩ := q; exact w873893 _ m
  · exact (w137568 _ q).trans (by_contra fun n => q ⟨fun i => ⟨μ i, Nat.lt_succ_of_le ((monomial_le_degreeOf i (mem_support_iff.2
      (Ne.symm n))).trans ((degreeOf_le_totalDegree P i).trans h))⟩, Finsupp.ext fun _ => rfl⟩)
theorem w670791 (c : w463224 σ d → K) : (w855738 c).totalDegree ≤ Fintype.card σ * d := totalDegree_finsetSum_le fun m _ =>
  (totalDegree_monomial_le _ _).trans ((Finsupp.sum_fintype _ _ fun _ => rfl).trans_le
    (Finset.sum_le_card_nsmul _ _ d fun i _ => Nat.le_of_lt_succ (m i).2))
theorem w584807 {c : w463224 σ d → K} (h : ∀ m, w123946 R (c m)) (l : Fintype.card σ * d ≤ R) : v071449 R (w855738 c) := ⟨(w670791 c).trans l, fun μ => by
  by_cases q : μ ∈ Set.range (w097175 : w463224 σ d → _)
  · obtain ⟨m, rfl⟩ := q; exact (w873893 c m).symm ▸ h m
  · exact (w137568 c q).symm ▸ w031921 (w008539 (h 0))⟩
instance v921748.w855738 {f : α → σ → K} {g : α → w463224 σ d → K} [h : w299855 K s f i] [h' : w299855 K s g j] [w219439 s (Fintype.card σ) k] [w219439 s d l] :
    v921748 K s (fun a => eval (f a) (w855738 (g a))) (max (max i j) (max k l) + 9) := by
  have := h.p; have := h'.p
  have : w219439 s (v811181 K α) i := ⟨h.p.c⟩
  exact v921748.v694194 ⟨o097893 s _ _, v132842 s _⟩ fun a => w759373 _ _
theorem v921748.w130823 {P : MvPolynomial σ K} (p : v071449 R P) [w219439 s R j] [w219439 s (Fintype.card σ) k] (α : Type) [v405338 K α] (f : α → σ → K) (i : ℕ)
    [h : w299855 K s f i] : v921748 K s (fun a => eval (f a) P) (max i (max j k) + 9) := by
  have : w219439 s (v811181 K α) i := ⟨h.p.c⟩
  have : w779472 K s (fun m : w463224 σ R => P.coeff (w097175 m)) j := ⟨fun m => w758391 (p.2 _) (o097893 s _ _)⟩
  have := v921748.w855738 (s := s) (f := f) (g := fun (_ : α) (m : w463224 σ R) => P.coeff (w097175 m)) (j := max i j) (h' := ⟨v921748.const⟩)
  exact this.up.v694194 fun a => by rw [w063568 p.1]
theorem w621070 (b : w524132 R) (n : Fintype.card σ ≤ R) {P Q : MvPolynomial σ K} (p : v071449 R P) (q : v071449 R Q) {x : σ → K} {z : K}
    (u : eval x Q ≠ 0) (e : z * eval x Q = eval x P) : w816339 K (A 1 R) x z := by
  have : w219439 (w407511 b) (Fintype.card σ) 0 := ⟨n⟩
  have := v921748.w130823 (s := w407511 b) p
  have := v921748.w130823 (s := w407511 b) q
  exact w272860 (φ := fun a : (σ → K) × K => a.2 * eval a.1 Q - eval a.1 P) (mono (v132842 (w407511 b) 30) (w102175 b 30)) (sub_eq_zero.2 e)
    ⟨z + 1, by rwa [← e, add_mul, one_mul, add_sub_cancel_left]⟩
theorem w307156 (b : w524132 R) (n : Fintype.card σ ≤ R) {q : Ideal (MvPolynomial σ ℂ)} (h : q = Ideal.span {f ∈ q | v071449 R f}) :
    w671894 (A 1 R) fun x : σ → ℂ => x ∈ zeroLocus ℂ q := by
  have : w219439 (w407511 b) (Fintype.card σ) 0 := ⟨n⟩
  intro _ x _ y e m
  rw [h, zeroLocus_span]
  intro f t
  obtain ⟨P, p, u⟩ := mono (v921748.w130823 (s := w407511 b) t.2 _ id _).h (w102175 b _ (by decide)) ()
  have := (e P 0 p (C_0 (σ := σ × Unit) (R := ℂ) ▸ w907492 (w031921 (w008539 (p.2 0))))).1 (((u x).symm.trans (m f t.1)).trans (map_zero _).symm)
  exact (u y).trans (this.trans (map_zero _))
end w399838.K
