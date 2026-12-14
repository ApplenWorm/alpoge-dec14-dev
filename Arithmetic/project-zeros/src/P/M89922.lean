module

public import P.M09698
public import P.M40442
public import P.M91997
public import P.M70164
public import P.M30320
public import P.M41127
public import P.M38826
public import P.M70864
public import P.M48550
public import P.M73837
public import P.M74183
public import P.M50030
public import P.M59847

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.w125510

open w883580 w357961 w357961.w080701 w903466 w920300.w047857


private theorem w529187 {X : Type} [MetricSpace X] [w903466 X] [v767560 X] {ι : Type}
    (s : Finset ι) (u v : ι → X) : dist (w381257 s u) (w381257 s v) ≤ ∑ i ∈ s, dist (u i) (v i) := by
  unfold w381257
  rw [← Finset.sum_map_toList]
  induction s.toList with
  | nil => simp
  | cons i l ih =>
    simp only [List.map_cons, List.foldr_cons, List.sum_cons]
    exact (w933315 _ _ _ _).trans (add_le_add le_rfl ih)

private def w445359 {σ : Type} {Γ Δ : σ → Type} : ((∀ α, Γ α) × (∀ α, Δ α)) ≃ (∀ α, Γ α × Δ α) where
  toFun p α := (p.1 α, p.2 α)
  invFun f := (fun α => (f α).1, fun α => (f α).2)
  left_inv _ := rfl
  right_inv _ := rfl

theorem w608471 (w : w883580.w178017) {sc : w816080} {σ : Type} [Fintype σ] [DecidableEq σ] {Q Q₂ : σ → ℕ}
    [∀ α, NeZero (Q α)] [∀ α, NeZero (Q₂ α)] {s : σ → ℕ → ℝ → ℝ≥0}
    (J : ∀ α, w.w514595 sc (Q α) (s α)) (J₂ : ∀ α, w.w514595 sc (Q₂ α) (s α))
    (hQ₂ : ∀ α, 4 * (Q α : ℝ) ≤ sc.τ * Q₂ α) (hcard : ∀ α, (Q₂ α : ℝ) ≤ Real.exp sc.T)
    {Γ : Type} [Fintype Γ] {B : w131897 → ∀ α, ZMod (Q α)} {X : w131897 → Γ} {D : w131897 → ∀ α, ZMod (Q₂ α)}
    (hU : w369767 fun ω => (B ω, X ω, D ω)) (ν : Γ → σ → ℤ) {w223642 : ℝ} (hR : ∀ x α, |(ν x α : ℝ)| ≤ w223642)
    (w582426 : ∀ α, w223642 / Q α ≤ 1 / 8) :
    dist ((w889322.v361912 fun α => (J α).tow223076.tow889322).Y (fun ω α => B ω α + ((ν (X ω) α : ℤ) : ZMod (Q α))) ⊞₂
        w851296 w.A.tow058570 D)
      ((w889322.v361912 fun α => (J₂ α).tow223076.tow889322).Y
          (fun ω α => D ω α + ((((B ω α).val : ℤ) + ν (X ω) α : ℤ) : ZMod (Q₂ α))) ⊞₂
        w851296 w.A.tow058570 D) ≤
      ∑ α, (70 * sc.e + 20 * w176568 (2 * (w223642 / Q α) + 2 * sc.τ) sc.T) := by
  classical
  set A := w.A with hA
  set V : w131897 → ∀ α, ZMod (Q α) := fun ω α => B ω α + ((ν (X ω) α : ℤ) : ZMod (Q α)) with w885043
  have w762869 : w369767 (v908891 B (v908891 X D)) := hU
  have w287505 : w369767 (v908891 V (v908891 X D)) := by
    have := w369767.w153800 w762869 (fun p : Γ × (∀ α, ZMod (Q₂ α)) => fun α => ((ν p.1 α : ℤ) : ZMod (Q α)))
    exact this
  obtain ⟨hV, hXD, w193241⟩ := (w250976).1 w287505
  obtain ⟨hX, hD, w085066⟩ := (w250976).1 hXD
  have w017191 : Indep V D := w193241.mono (fun _ _ h => h) (fun ω ω' h => by
    simp only [v908891, Prod.mk.injEq] at h; exact h.2)
  have w415589 : w369767 (v908891 V D) := (w250976).2 ⟨hV, hD, w017191⟩
  have w465220 : w369767 fun ω α => (V ω α, D ω α) :=
    w063112.w523873 w415589 (w445359 (Γ := fun α => ZMod (Q α)) (Δ := fun α => ZMod (Q₂ α)))
  obtain ⟨w954047, w309106⟩ := (w834876 (E := fun α ω => (V ω α, D ω α))).1 w465220
  have w841965 : ∀ α, w369767 fun ω => V ω α := fun α => ((w250976).1 (w954047 α)).1
  have w202556 : ∀ α, w369767 fun ω => D ω α := fun α => ((w250976).1 (w954047 α)).2.1
  have w583471 : ∀ α, Indep (fun ω => V ω α) (fun ω => D ω α) := fun α => ((w250976).1 (w954047 α)).2.2
  have w583471 : ∀ α, Indep (fun ω => V ω α) (fun ω => D ω α) := fun α => ((w250976).1 (w954047 α)).2.2
  have w468990 : w380137 fun α ω => D ω α := ((w834876 (E := fun α ω => D ω α)).1 hD).2
  have hB : w369767 B := ((w250976).1 w762869).1
  have w145841 : ∀ α, w369767 fun ω => B ω α := fun α => ((w834876 (E := fun α ω => B ω α)).1 hB).1 α
  have w094820 : Indep B (v908891 X D) := ((w250976).1 w762869).2.2
  set w528299 : ∀ α, w131897 → ZMod (Q₂ α) := fun α ω => D ω α + ((((V ω α).val : ℤ)) : ZMod (Q₂ α)) with w326593
  set w615864 : ∀ α, w131897 → ZMod (Q₂ α) := fun α ω => D ω α + ((((B ω α).val : ℤ) + ν (X ω) α : ℤ) : ZMod (Q₂ α))
    with w383361
  have w841485 : ∀ α, w369767 (w528299 α) := by
    intro α
    have hp : w369767 (v908891 (fun ω => D ω α) (fun ω => V ω α)) := (w250976).2 ⟨w202556 α, w841965 α, (w583471 α).symm⟩
    exact w369767.v206528 (w369767.w153800 hp (fun v : ZMod (Q α) => (((v.val : ℤ)) : ZMod (Q₂ α))))
  have w508596 : w369767 (v908891 D (v908891 B X)) := by
    exact w063112.w523873 w762869
      (Equiv.mk (fun p => (p.2.2, (p.1, p.2.1))) (fun p => (p.2.1, (p.2.2, p.1))) (fun _ => rfl) (fun _ => rfl) :
        ((∀ α, ZMod (Q α)) × Γ × (∀ α, ZMod (Q₂ α))) ≃ ((∀ α, ZMod (Q₂ α)) × (∀ α, ZMod (Q α)) × Γ))
  have w026811 : ∀ α, w369767 (w615864 α) := by
    have h1 := w369767.v206528 (w369767.w153800 w508596 (fun p : (∀ α, ZMod (Q α)) × Γ =>
      fun α => ((((p.1 α).val : ℤ) + ν p.2 α : ℤ) : ZMod (Q₂ α))))
    exact fun α => ((w834876 (E := fun α ω => w615864 α ω)).1 h1).1 α
  have hunit : ∀ α, dist ((J₂ α).Y (w528299 α) ⊞₂ w851296 A.tow058570 (fun ω => D ω α))
      ((J α).Y (fun ω => V ω α) ⊞₂ w851296 A.tow058570 (fun ω => D ω α)) ≤ 50 * sc.e := by
    intro α
    have w149565 : Indep (fun ω => D ω α) (fun ω => V ω α) := (w583471 α).symm
    have w104274 : Indep (fun ω => D ω α) (w136914 fun ω => V ω α) :=
      w149565.mono (fun _ _ h => h) (fun ω ω' h => by simp only [w136914, h])
    have w173544 : (0 : ℝ) < Q₂ α := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
    refine w920300.v476208.w991921 w (J₂ α) (J α) (w856897 := 1) le_rfl (fun P _ => Nat.coprime_one_left _)
      (w202556 α).1 (by simpa [ZMod.card] using hcard α) (w841965 α) (w583471 α)
      (fun d : ZMod (Q₂ α) => ((d.val : ℕ) : ℤ)) (w841485 α) ?_
    have w069565 := w401992 (X := fun ω => D ω α) (V := w136914 fun ω => V ω α) (w202556 α) w104274 (m := Q α) (fun ω => by
      have h1 : (((V ω α).val : ℕ) : ℝ) < Q α := by exact_mod_cast ZMod.val_lt (V ω α)
      simp only [w136914]
      rw [abs_of_nonneg (by positivity)]
      push_cast
      exact h1.le)
    have hle : (Q α : ℝ) / Q₂ α ≤ sc.τ / 4 := by
      rw [div_le_div_iff₀ w173544 (by norm_num)]
      linarith [hQ₂ α]
    refine le_trans (le_of_eq ?_) (w069565.trans hle)
    simp [w136914, w528299, v156606]
  have w472331 : ∀ α, dist ((J₂ α).Y (w528299 α)) ((J₂ α).Y (w615864 α)) ≤
      20 * sc.e + 20 * w176568 (2 * (w223642 / Q α) + 2 * sc.τ) sc.T := by
    intro α
    refine w178017.w514595.w979577 w (J₂ α) (J₂ α) (w841485 α) (w026811 α) (by linarith [w582426 α]) ?_
    have w558741 : Indep (fun ω => B ω α) (fun ω => ν (X ω) α) :=
      w094820.mono (fun ω ω' h => by rw [h]) (fun ω ω' h => by
        simp only [v908891, Prod.mk.injEq] at h; rw [h.1])
    have w069565 := w401992 (X := fun ω => B ω α) (V := fun ω => ν (X ω) α) (w145841 α) w558741 (m := w223642)
      (fun ω => hR (X ω) α)
    refine le_trans ?_ w069565
    unfold v780494
    refine measureReal_mono (fun ω hω => ?_)
    simp only [Set.mem_ofPred_eq] at hω ⊢
    intro w713276
    apply hω
    have hne' : (((v156606 (fun ω => B ω α) (fun ω => ν (X ω) α) ω).val : ℤ)) = ((B ω α).val : ℤ) + ν (X ω) α := w713276
    have w012486 : w528299 α ω = w615864 α ω := by
      show D ω α + ((((V ω α).val : ℤ)) : ZMod (Q₂ α)) =
        D ω α + ((((B ω α).val : ℤ) + ν (X ω) α : ℤ) : ZMod (Q₂ α))
      rw [← hne']
      rfl
    show (((w528299 α ω).val : ℤ)) = ((w615864 α ω).val : ℤ)
    rw [w012486]
  have w419476 : ∀ α, (J α).Y (fun ω => V ω α) ∈ w883580.w816920 A (fun ω => (V ω α, D ω α)) := fun α =>
    ⟨v050344.mono ((J α).fix _ (w841965 α)) (fun ω ω' h => congrArg Prod.fst h), (J α).mean _ (w841965 α)⟩
  have w379457 : ∀ α, (J₂ α).Y (w528299 α) ∈ w883580.w816920 A (fun ω => (V ω α, D ω α)) := fun α =>
    ⟨v050344.mono ((J₂ α).fix _ (w841485 α)) (fun ω ω' h => by
      have h1 : V ω α = V ω' α := congrArg Prod.fst h
      have h2 : D ω α = D ω' α := congrArg Prod.snd h
      simp only [w528299, h1, h2]), (J₂ α).mean _ (w841485 α)⟩
  have w488384 : ∀ α, w851296 A.tow058570 (fun ω => D ω α) ∈ w883580.w816920 A (fun ω => (V ω α, D ω α)) := fun α =>
    ⟨v050344.mono (w866599 (w202556 α).1) (fun ω ω' h => congrArg Prod.snd h),
      w920300.v477383.w521421 (w := w) _ (w202556 α).1⟩
  have w184031 : w851296 A.tow058570 D = w381257 Finset.univ fun α => w851296 A.tow058570 fun ω => D ω α :=
    (w883580.w950493 A w468990 (fun α => (w202556 α).1)).symm
  have w238721 := (w883580.w734171 A w309106 w419476 w488384).2
  have w051163 := (w883580.w734171 A w309106 w379457 w488384).2
  change dist (w381257 Finset.univ (fun α => (J α).Y fun ω => V ω α) ⊞₂ w851296 A.tow058570 D)
    (w381257 Finset.univ (fun α => (J₂ α).Y (w615864 α)) ⊞₂ w851296 A.tow058570 D) ≤ _
  have h1 : dist (w381257 Finset.univ (fun α => (J α).Y fun ω => V ω α) ⊞₂ w851296 A.tow058570 D)
      (w381257 Finset.univ (fun α => (J₂ α).Y (w528299 α)) ⊞₂ w851296 A.tow058570 D) ≤ ∑ α : σ, 50 * sc.e := by
    rw [w184031, w238721, w051163]
    refine (w529187 _ _ _).trans (Finset.sum_le_sum fun α _ => ?_)
    rw [dist_comm]
    exact hunit α
  have h2 : dist (w381257 Finset.univ (fun α => (J₂ α).Y (w528299 α)) ⊞₂ w851296 A.tow058570 D)
      (w381257 Finset.univ (fun α => (J₂ α).Y (w615864 α)) ⊞₂ w851296 A.tow058570 D) ≤
      ∑ α, (20 * sc.e + 20 * w176568 (2 * (w223642 / Q α) + 2 * sc.τ) sc.T) := by
    refine (w933315 _ _ _ _).trans ?_
    rw [dist_self, add_zero]
    exact (w529187 _ _ _).trans (Finset.sum_le_sum fun α _ => w472331 α)
  calc _ ≤ _ := dist_triangle _ _ _
    _ ≤ _ := add_le_add h1 h2
    _ = _ := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun α _ => ?_
      ring


private theorem w380621 {K : Type} [Field K] {W : w058570 K} [W.IsDense] {Γ Δ : Type} {Z : w131897 → Γ}
    {Z' : w131897 → Δ} (h : Indep Z Z') {N u : W.M.F} (hN : w521195 N) (w945698 : v050344 Z N) (hu : v050344 Z' u) : w530770 N u = 0 := by
  have e := w368836.w627729 h hN w945698 (w357961.w080701.v887503.w918122 Z') hu
  rwa [w360789, w468558] at e

private theorem w446847 (A : v746865) {κ : Type} [Fintype κ] {Γ : κ → Type} {w975236 : ∀ k, w131897 → Γ k}
    (hX : w380137 w975236) {x : κ → A.M.F} (hx : ∀ k, x k ∈ w883580.w816920 A (w975236 k)) :
    w225675 (w381257 Finset.univ x) ^ 2 = ∑ k, w225675 (x k) ^ 2 := by
  have h0 : ∀ k, (0 : A.M.F) ∈ w883580.w816920 A (w975236 k) := fun k => ⟨w357961.w080701.v887503.w918122 _, w560912.w745794⟩
  have e := (w883580.w734171 A hX hx h0).1
  rw [w357961.w080701.w352282.w131576 (fun _ _ => rfl)] at e
  exact e

private theorem w456797 (A : v746865) {κ : Type} [Fintype κ] {Γ : κ → Type} {w975236 : ∀ k, w131897 → Γ k}
    (hX : w380137 w975236) {x f : κ → A.M.F} (hx : ∀ k, x k ∈ w883580.w816920 A (w975236 k))
    (hf : ∀ k, f k ∈ w883580.w816920 A (w975236 k)) :
    w530770 (w381257 Finset.univ x) (w381257 Finset.univ f) = ∑ k, w530770 (x k) (f k) := by
  have hxf : ∀ k, x k ⊞₂ f k ∈ w883580.w816920 A (w975236 k) :=
    fun k => (w883580.w471628 A (w975236 k)).box (x k) (hx k) (f k) (hf k)
  have e1 := w909958 (w381257 Finset.univ x) (w381257 Finset.univ f)
  rw [(w883580.w734171 A hX hx hf).2, w446847 A hX hxf, w446847 A hX hx, w446847 A hX hf] at e1
  have e2 : ∀ k, w225675 (x k ⊞₂ f k) ^ 2 = w225675 (x k) ^ 2 + w225675 (f k) ^ 2 + 2 * w530770 (x k) (f k) :=
    fun k => w909958 _ _
  simp only [e2, Finset.sum_add_distrib, ← Finset.mul_sum] at e1
  linarith

theorem w238654 (w : w883580.w178017) {σ : Type} [Fintype σ] [DecidableEq σ] {Q : σ → ℕ}
    [∀ α, NeZero (Q α)] {N : ℕ} [NeZero N] (F : ∀ α, w889322 w (ZMod (Q α))) {Γ : Type} [Fintype Γ]
    {B : w131897 → ∀ α, ZMod (Q α)} {E : w131897 → Γ} {Ξ : w131897 → σ → ZMod N} (hU : w369767 (v908891 B (v908891 E Ξ)))
    (ν : Γ → σ → ℤ) {o : ℝ}
    (w346592 : ∀ α (B₀ : w131897 → ZMod (Q α)) (X₀ : w131897 → ZMod N), w369767 (v908891 B₀ X₀) →
      w530770 ((F α).Y (v156606 B₀ (w136914 X₀))) (w851296 w.A.tow058570 B₀) ≤ o) :
    w530770 ((w889322.v361912 F).Y (fun ω α => B ω α + ((ν (E ω) α + ((Ξ ω α).val : ℤ) : ℤ) : ZMod (Q α))))
      (w851296 w.A.tow058570 B) ≤ Fintype.card σ * o := by
  classical
  set w858269 : w131897 → ∀ α, ZMod (Q α) := fun ω α => B ω α + ((ν (E ω) α : ℤ) : ZMod (Q α)) with w015746
  have w484562 : w369767 (v908891 w858269 (v908891 E Ξ)) :=
    w369767.w153800 hU (fun p : Γ × (σ → ZMod N) => fun α => ((ν p.1 α : ℤ) : ZMod (Q α)))
  obtain ⟨hB0, w504603, w735049⟩ := (w250976).1 w484562
  obtain ⟨hE, w943557, w242581⟩ := (w250976).1 w504603
  obtain ⟨hB, -, hBi⟩ := (w250976).1 hU
  have w550553 : Indep B E := hBi.mono (fun _ _ h => h) (fun ω ω' h => by
    simp only [v908891, Prod.mk.injEq] at h; exact h.1)
  have w570553 : Indep w858269 E := w735049.mono (fun _ _ h => h) (fun ω ω' h => by
    simp only [v908891, Prod.mk.injEq] at h; exact h.1)
  have w069548 : Indep E (v908891 w858269 Ξ) := (Indep.v084743 w735049 w242581).2
  have w044033 : w369767 (v908891 w858269 Ξ) := (w250976).2 ⟨hB0, w943557, w735049.mono (fun _ _ h => h) (fun ω ω' h => by
    simp only [v908891, Prod.mk.injEq] at h; exact h.2)⟩
  let e : (∀ α, ZMod (Q α)) × (σ → ZMod N) ≃ ∀ α, ZMod (Q α) × ZMod N :=
    { toFun := fun p α => (p.1 α, p.2 α)
      invFun := fun f => (fun α => (f α).1, fun α => (f α).2)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hZU : w369767 (fun ω α => ((fun α ω => (w858269 ω α, Ξ ω α)) : ∀ α, w131897 → ZMod (Q α) × ZMod N) α ω) :=
    w357961.w080701.w063112.w523873 w044033 e
  obtain ⟨w410157, w750698⟩ := w834876.1 hZU
  obtain ⟨w623954, w814633⟩ := w834876.1 (show w369767 (fun ω α => ((fun α ω => w858269 ω α) : ∀ α, w131897 → ZMod (Q α)) α ω)
    from hB0)
  set V : w131897 → ∀ α, ZMod (Q α) := fun ω α => B ω α + ((ν (E ω) α + ((Ξ ω α).val : ℤ) : ℤ) : ZMod (Q α)) with w885043
  set x : σ → w.A.M.F := fun α => (F α).Y (v156606 (fun ω => w858269 ω α) (w136914 (fun ω => Ξ ω α))) with w099048
  set f : σ → w.A.M.F := fun α => w851296 w.A.tow058570 (fun ω => w858269 ω α) with w388461
  have w833412 : V = fun ω => w858269 ω + (fun α => (((Ξ ω α).val : ℤ) : ZMod (Q α))) := by
    funext ω α
    simp only [w885043, w015746, Pi.add_apply]
    push_cast
    ring
  have hVU : w369767 V := by
    rw [w833412]
    exact w369767.v206528 (w369767.w153800 w044033 (fun ξ : σ → ZMod N => fun α => (((ξ α).val : ℤ) : ZMod (Q α))))
  have w167635 : (w889322.v361912 F).Y V = w381257 Finset.univ x := by
    show w889322.w467756 F V = _
    unfold w889322.w467756
    refine w660159 (fun α _ => ?_)
    simp only [w099048]
    congr 1
    funext ω
    simp only [w885043, w015746, v156606, w136914]
    push_cast
    ring
  have w800729 : ∀ α, w369767 (v156606 (fun ω => w858269 ω α) (w136914 (fun ω => Ξ ω α))) := fun α =>
    w369767.v206528 (w369767.w153800 (w410157 α) (fun ξ : ZMod N => ((ξ.val : ℤ) : ZMod (Q α))))
  have hx : ∀ α, x α ∈ w883580.w816920 w.A (fun ω => (w858269 ω α, Ξ ω α)) := fun α =>
    ⟨v050344.mono ((F α).fix _ (w800729 α)) (fun ω ω' h => by
      simp only [Prod.mk.injEq] at h
      simp only [v156606, w136914, h.1, h.2]), (F α).mean _ (w800729 α)⟩
  have hf : ∀ α, f α ∈ w883580.w816920 w.A (fun ω => (w858269 ω α, Ξ ω α)) := fun α =>
    ⟨v050344.mono (w866599 (w623954 α).1) (fun ω ω' h => by
      simp only [Prod.mk.injEq] at h
      exact h.1), w920300.v477383.w521421 _ (w623954 α).1⟩
  have w302226 : w851296 w.A.tow058570 w858269 = w381257 Finset.univ f :=
    (w883580.w950493 w.A w814633 (fun α => (w623954 α).1)).symm
  have w963913 : v050344 (v908891 w858269 Ξ) ((w889322.v361912 F).Y V) := v050344.mono ((w889322.v361912 F).fix V hVU) (fun ω ω' h => by
    simp only [v908891, Prod.mk.injEq] at h
    simp only [w833412, h.1, h.2])
  have h1 : w530770 ((w889322.v361912 F).Y V) (w851296 w.A.tow058570 B) + w530770 ((w889322.v361912 F).Y V) (w851296 w.A.tow058570 E) ≤
      w530770 ((w889322.v361912 F).Y V) (w851296 w.A.tow058570 (v908891 B E)) := by
    rw [(w878789 w550553).1]
    exact w903466.w828581 _ _ _
  have h2 : w851296 w.A.tow058570 (v908891 B E) = w851296 w.A.tow058570 (v908891 w858269 E) := by
    refine w715882 (fun ω ω' h => ?_) (fun ω ω' h => ?_)
    · simp only [v908891, Prod.mk.injEq] at h ⊢
      refine ⟨?_, h.2⟩
      funext α
      have h' := congrFun h.1 α
      simp only [w015746, h.2] at h'
      exact add_right_cancel h'
    · simp only [v908891, Prod.mk.injEq] at h ⊢
      refine ⟨?_, h.2⟩
      funext α
      simp only [w015746, h.1, h.2]
  have h3 : w530770 ((w889322.v361912 F).Y V) (w851296 w.A.tow058570 (v908891 w858269 E)) =
      w530770 ((w889322.v361912 F).Y V) (w851296 w.A.tow058570 w858269) := by
    rw [(w878789 w570553).1, w044525, w661912, w044525 ((w889322.v361912 F).Y V)]
    exact w368836.w627729 w069548 (w386961 hE.1) (w866599 hE.1)
      (v050344.mono (w866599 hB0.1) (fun ω ω' h => by simp only [v908891, Prod.mk.injEq] at h; exact h.1)) w963913
  have h4 : w530770 ((w889322.v361912 F).Y V) (w851296 w.A.tow058570 E) = 0 := by
    rw [w044525]
    exact w380621 w069548 (w386961 hE.1) (w866599 hE.1) w963913
  have h5 : w530770 ((w889322.v361912 F).Y V) (w851296 w.A.tow058570 w858269) = ∑ α, w530770 (x α) (f α) := by
    rw [w167635, w302226]
    exact w456797 w.A w750698 hx hf
  have w911673 : ∑ α, w530770 (x α) (f α) ≤ ∑ _α : σ, o :=
    Finset.sum_le_sum fun α _ => w346592 α (fun ω => w858269 ω α) (fun ω => Ξ ω α) (w410157 α)
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at w911673
  show w530770 ((w889322.v361912 F).Y V) (w851296 w.A.tow058570 B) ≤ _
  rw [h2, h3, h4] at h1
  linarith

end w920300.w125510
