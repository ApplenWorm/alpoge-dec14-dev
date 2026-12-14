import P.M40018
import P.M36641

set_option autoImplicit false

noncomputable section

namespace w675311.E.w367924
open MvPolynomial w419881 w419881.w688233 w419881.w351627 w341306.w618655 w341306.w618655.w935852

theorem w428867 {J V : Type} [Fintype J] (G : J → MvPolynomial V ℂ) (f : MvPolynomial J ℂ) {N : ℕ}
    (h : ∀ j, (G j).totalDegree ≤ N) : (aeval G f).totalDegree ≤ f.totalDegree * N := by
  rw [aeval_def, eval₂_eq']
  refine totalDegree_finsetSum_le fun d m => (totalDegree_mul _ _).trans ?_
  rw [algebraMap_eq, totalDegree_C, zero_add]
  refine (totalDegree_finsetProd _ _).trans ((Finset.sum_le_sum fun j _ =>
    (totalDegree_pow _ _).trans (Nat.mul_le_mul_left _ (h j))).trans ?_)
  rw [← Finset.sum_mul]
  exact Nat.mul_le_mul_right _ ((Finsupp.sum_fintype d (fun _ e => e) fun _ => rfl).ge.trans (le_totalDegree m))

theorem w372316 {V : Type} {p N : ℕ} (M : Matrix (Fin p) (Fin p) (MvPolynomial V ℂ)) (h : ∀ i j, (M i j).totalDegree ≤ N) :
    M.det.totalDegree ≤ p * N := by
  rw [Matrix.det_apply']
  refine totalDegree_finsetSum_le fun s _ => (totalDegree_mul _ _).trans ?_
  rw [← map_intCast (C : ℂ →+* MvPolynomial V ℂ), totalDegree_C, zero_add]
  refine (totalDegree_finsetProd _ _).trans ((Finset.sum_le_card_nsmul _ _ N fun i _ => h _ _).trans_eq ?_)
  rw [Finset.card_univ, Fintype.card_fin, smul_eq_mul]

variable (K : w032377) {Γ Δ : w632472} {σ : Δ.α → Γ.α} {V J J' : Γ.α → Type} [∀ a, w707904 (V a)] [∀ a, w707904 (J a)] [∀ a, w707904 (J' a)]
  {f g : ∀ a, MvPolynomial (V a) ℂ} {G : ∀ a, J a → MvPolynomial (V a) ℂ} {G' : ∀ a, J' a → MvPolynomial (V a) ℂ}
  {N : Γ.α → ℕ}
include K

theorem w475760 (n : w417231 Γ N) (d : ∀ a, (f a).totalDegree ≤ N a) (h : ∀ Δ σ, v838904 Γ Δ σ → ∀ x : ∀ b, V (σ b) → ℂ, w295602 Δ x →
    w193074 Δ fun b => eval (x b) (f (σ b))) : w309431 Γ f := ⟨⟨N, n, d⟩, h _ _ (w454046 K Γ V) _ (v098781 K Γ V)⟩

theorem w929688 (h : ∀ Δ σ, v838904 Γ Δ σ → ∀ j : ∀ b, J (σ b), w063846 Δ j → w309431 Δ fun b => G (σ b) (j b)) :
    w309431 (Γ.w899098 J) fun z => G z.1 z.2 := h _ _ (v653153 K Γ J) _ (v933449 K Γ J)

theorem w012166 (m : v838904 Γ Δ σ) (h : w309431 (Γ.w899098 J) fun z => G z.1 z.2) {j : ∀ b, J (σ b)} (hj : w063846 Δ j) :
    w309431 Δ fun b => G (σ b) (j b) := (w462872 K (((K.mor Γ J).2.2.2.2.2 Δ σ m).2.1 j hj) h :)

theorem w631486 [∀ a, Fintype (J a)] (t : w568236 Γ J) (h : w309431 (Γ.w899098 J) fun z => G z.1 z.2) :
    ∃ N, w417231 Γ N ∧ ∀ a, ∑ j, (G a j).totalDegree ≤ N a ∧ ∀ j, (G a j).totalDegree ≤ N a := by
  obtain ⟨⟨N, n, d⟩, -⟩ := h
  have k : ∀ a, ∑ j, (G a j).totalDegree ≤ ∑ j, N ⟨a, j⟩ := fun a => Finset.sum_le_sum fun j _ => d ⟨a, j⟩
  exact ⟨fun a => ∑ j, N ⟨a, j⟩, (K.num.2.2.2.2 Γ J t).1 (fun a j => N ⟨a, j⟩) n, fun a => ⟨k a, fun j =>
    (Finset.single_le_sum (f := fun j => (G a j).totalDegree) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)).trans (k a)⟩⟩

theorem w388578 {i : ∀ a, V a} (h : w063846 Γ i) : w309431 Γ fun a => X (i a) :=
  w475760 K (w220534 1) (fun _ => (totalDegree_X _).le) fun _ _ m _ hx => w789581 (w156992 K hx (w184345 K m h)) fun _ => eval_X _

theorem w443216 {t : Γ.α → ℂ} (h : w193074 Γ t) : w309431 Γ fun a => (C (t a) : MvPolynomial (V a) ℂ) :=
  w475760 K (w220534 0) (fun _ => (totalDegree_C _).le) fun _ _ m _ _ => w789581 (w485854 K m h) fun _ => eval_C _

theorem w582676 (h : w309431 Γ f) (h' : w309431 Γ g) : w309431 Γ fun a => f a + g a := by
  obtain ⟨⟨N, n, d⟩, t⟩ := h
  obtain ⟨⟨N', n', d'⟩, t'⟩ := h'
  exact ⟨⟨_, w317951 K n n', fun a => (totalDegree_add _ _).trans (max_le ((d a).trans (Nat.le_add_right _ _))
    ((d' a).trans (Nat.le_add_left _ _)))⟩, w789581 (ad K t t') fun _ => map_add _ _ _⟩

theorem w486418 (h : w309431 Γ f) (k : w417231 Γ N) : w309431 Γ fun a => f a ^ N a := by
  obtain ⟨⟨N', n, d⟩, t⟩ := h
  exact ⟨⟨_, w898308 K k n, fun a => (totalDegree_pow _ _).trans (Nat.mul_le_mul_left _ (d a))⟩,
    w789581 (w857491 K t (w408590 K (w454046 K Γ V) k)) fun _ => map_pow _ _ _⟩

variable [∀ a, Fintype (V a)] (v : w568236 Γ V)
include v

theorem w813572 (m : v838904 Γ Δ σ) (h : w309431 (Γ.w899098 J) fun z => G z.1 z.2) {x : ∀ b, V (σ b) → ℂ} (hx : w295602 Δ x) :
    w295602 Δ fun b j => eval (x b) (G (σ b) j) :=
  w909490 K fun _ _ m' _ hj => w130823 K (w864074 K (v879687 K m m') v) (w012166 K (v879687 K m m') h hj) (w119351 K m' hx)

theorem w960483 (w097175 : w803312) {p : Γ.α → ℕ} {M : ∀ a, Fin (p a) × Fin (p a) → MvPolynomial (V a) ℂ} (hp : w417231 Γ p)
    (h : w309431 (Γ.w899098 fun a => Fin (p a) × Fin (p a)) fun z => M z.1 z.2) : w309431 Γ fun a => (Matrix.of fun i j => M a (i, j)).det := by
  obtain ⟨N, n, d⟩ := w631486 K (w917920 K (w616670 K hp) (w616670 K hp)) h
  exact w475760 K (w898308 K hp n) (fun a => w372316 _ fun i j => (d a).2 (i, j)) fun _ _ m _ hx =>
    w789581 (w097175.2.2.2 _ _ _ (w408590 K m hp) (w813572 K v m h hx)) fun _ => RingHom.map_det _ _

variable [∀ a, Fintype (J a)] (t : w568236 Γ J) (h : w309431 (Γ.w899098 J) fun z => G z.1 z.2)
include t h

theorem w752326 : w309431 Γ fun a => ∑ j, G a j := by
  obtain ⟨N, n, d⟩ := w631486 K t h
  exact w475760 K n (fun a => totalDegree_finsetSum_le fun j _ => (d a).2 j) fun _ _ m _ hx =>
    w789581 (w942729 K (w864074 K m t) (w813572 K v m h hx)) fun _ => map_sum _ _ _

theorem w002124 : w309431 Γ fun a => ∏ j, G a j := by
  obtain ⟨N, n, d⟩ := w631486 K t h
  exact w475760 K n (fun a => (totalDegree_finsetProd _ _).trans (d a).1) fun _ _ m _ hx =>
    w789581 (v780494 K (w864074 K m t) (w813572 K v m h hx)) fun _ => map_prod _ _ _

theorem w366505 {f : ∀ a, MvPolynomial (J a) ℂ} (hf : w309431 Γ f) : w309431 Γ fun a => aeval (G a) (f a) := by
  obtain ⟨N, n, d⟩ := w631486 K t h
  obtain ⟨N', n', d'⟩ := hf.1
  exact w475760 K (w898308 K n' n) (fun a => (w428867 _ _ (d a).2).trans (Nat.mul_le_mul_right _ (d' a))) fun _ _ m _ hx =>
    w789581 (w130823 K (w864074 K m t) (w462872 K m hf) (w813572 K v m h hx)) fun _ => eval₂Hom_bind₁ _ _ _ _

theorem w073996 (h' : w309431 (Γ.w899098 J') fun z => G' z.1 z.2) :
    w309431 (Γ.w899098 fun a => J a ⊕ J' a) fun z => Sum.elim (G z.1) (G' z.1) z.2 := by
  obtain ⟨N, ⟨r, pr, e⟩, d⟩ := h.1
  obtain ⟨N', ⟨r', w634831, e'⟩, d'⟩ := h'.1
  have q : Primrec fun c : ℕ => c.unpair.1.pair (c.unpair.2 / 2) := Primrec₂.natPair.comp (Primrec.fst.comp Primrec.unpair)
    (Primrec.nat_div.comp (Primrec.snd.comp Primrec.unpair) (.const 2))
  have up : ∀ a n c : ℕ, c / 2 = n → (a.pair c).unpair.1.pair ((a.pair c).unpair.2 / 2) = a.pair n := fun a n c e => by
    rw [Nat.unpair_pair, e]
  refine w475760 K (Γ := Γ.w899098 fun a => J a ⊕ J' a) (V := fun z => V z.1) ⟨_, Primrec.nat_add.comp (pr.comp q) (w634831.comp q), fun _ => rfl⟩ ?_
    fun Δ σ m x hx => ?_
  · rintro ⟨a, j | j⟩
    · refine ((d ⟨a, j⟩).trans_eq ((e ⟨a, j⟩).trans (congrArg r ?_))).trans (Nat.le_add_right _ _)
      exact (up (Γ.enc a) (w707904.cd j) (2 * w707904.cd j) (by omega)).symm
    · refine ((d' ⟨a, j⟩).trans_eq ((e' ⟨a, j⟩).trans (congrArg r' ?_))).trans (Nat.le_add_left _ _)
      exact (up (Γ.enc a) (w707904.cd j) (2 * w707904.cd j + 1) (by omega)).symm
  · have m' := v879687 K (v653153 K Γ fun a => J a ⊕ J' a) m
    refine w789581 (w156992 K (w219778 K (w864074 K m' t) (w813572 K v m' h hx) (w813572 K v m' h' hx)) (w184345 K m (v933449 K Γ fun a => J a ⊕ J' a))) fun b => ?_
    show eval (x b) (Sum.elim _ _ (σ b).2) = Sum.elim _ _ (σ b).2
    rcases (σ b).2 with j | j <;> rfl

theorem w157937 : v568754 Γ fun a => {x | x ≠ 0 ∧ ∀ j, eval x (G a j) = 0} :=
  w464246 K (v713283 K (w253926 K (w864074 K (w454046 K Γ V) v) (v098781 K Γ V) (y := fun _ _ => 0) (v356603 K _)))
    (w379053 K (w864074 K (w454046 K Γ V) t) (eq K (w813572 K v (w454046 K Γ V) h (v098781 K Γ V)) (v356603 K _)))

omit t [∀ a, Fintype (J a)] in
theorem w720622 (w097175 : w803312) {c : Γ.α → ℕ} (hc : w417231 Γ c) :
    w309431 (Γ.w899098 fun a => (Fin (c a) → J a) × (Fin (c a) → V a)) fun z =>
      (Matrix.of fun i j => pderiv (z.2.2 j) (G z.1 (z.2.1 i))).det :=
  w929688 K (G := fun a (u : (Fin (c a) → J a) × (Fin (c a) → V a)) => (Matrix.of fun i j => pderiv (u.2 j) (G a (u.1 i))).det)
    fun _ σ m u hu => w960483 K (w864074 K m v) w097175 (M := fun b w => pderiv ((u b).2 w.2) (G (σ b) ((u b).1 w.1))) (w408590 K m hc)
      (w929688 K (G := fun b (w : Fin (c (σ b)) × Fin (c (σ b))) => pderiv ((u b).2 w.2) (G (σ b) ((u b).1 w.1))) fun _ _ m' _ hw =>
        w590837 K (w864074 K (v879687 K m m') v) (w012166 K (v879687 K m m') h (v696560 K (w184345 K m' (w714907 K hu).1) (w714907 K hw).1))
          (v696560 K (w184345 K m' (w714907 K hu).2) (w714907 K hw).2))

end w675311.E.w367924
