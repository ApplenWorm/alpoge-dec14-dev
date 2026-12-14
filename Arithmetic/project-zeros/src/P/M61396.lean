module

public import P.M93831
public import P.M27847
public import P.M76414
public import P.M66763
public import P.M44888
public import P.M25890
public import P.M63565
public import P.M47067
public import P.M30268
public import P.M01095
public import P.M95100
public import P.M51289
public import P.M87397

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.w593375.w276183

open w883580 w357961 w357961.w080701 w903466

def w156245 {σ : Type} (Γ Δ : σ → Type) : ((∀ α, Γ α) × (∀ α, Δ α)) ≃ (∀ α, Γ α × Δ α) where
  toFun p α := (p.1 α, p.2 α)
  invFun f := (fun α => (f α).1, fun α => (f α).2)
  left_inv _ := rfl
  right_inv _ := rfl

def w415289 {σ : Type} {q v : σ → ℕ} (Ω : σ → ℕ) (P : ℕ) (α : σ)
    (p : (∀ α, ZMod (q α)) × (∀ α, Fin (v α))) : ZMod P × ℕ × Fin (v α) :=
  (((p.1 α).val : ZMod P), (p.1 α).val / Ω α, p.2 α)

variable {σ : Type} [Fintype σ] [DecidableEq σ] {q v : σ → ℕ} [∀ α, NeZero (q α)]

theorem w887250 (Ω : σ → ℕ) (P : ℕ) {E : w131897 → (∀ α, ZMod (q α)) × (∀ α, Fin (v α))}
    (hE : w369767 E) : w380137 fun α ω => w415289 Ω P α (E ω) := by
  have h1 : w369767 fun ω α => ((E ω).1 α, (E ω).2 α) := w063112.w523873 hE (w156245 _ _)
  have h2 : w380137 fun α ω => ((E ω).1 α, (E ω).2 α) :=
    ((w834876 (E := fun α ω => ((E ω).1 α, (E ω).2 α))).mp h1).2
  exact w908958 h2 fun α (p : ZMod (q α) × Fin (v α)) => (((p.1).val : ZMod P), p.1.val / Ω α, p.2)

theorem w173358 (A : v746865) (Ω : σ → ℕ) (P : ℕ) (s : σ → ℝ≥0) :
    w762319 (fun E : w131897 → (∀ α, ZMod (q α)) × (∀ α, Fin (v α)) =>
      w883580.w392675 A.tow058570 (fun α ω => w415289 Ω P α (E ω)) s) := by
  refine ⟨fun g E hE => ?_, fun E hE => ?_⟩
  · have hL : ∀ α, Loc fun ω => w415289 Ω P α (E ω) := fun α => hE.1.comp (w415289 Ω P α)
    unfold w883580.w392675
    rw [w093033]
    congr 1
    funext α
    rw [smul_comm g (s α), w700113 g (hL α)]
    rfl
  · exact w755866 A.prod (w163679 (fun α => hE.1.comp (w415289 Ω P α)) s)

theorem w195638 (A : v746865) (Ω : σ → ℕ) (P : ℕ) (s : σ → ℝ≥0)
    {E : w131897 → (∀ α, ZMod (q α)) × (∀ α, Fin (v α))} (hE : w369767 E) :
    w950391 A (w883580.w392675 A.tow058570 (fun α ω => w415289 Ω P α (E ω)) s) :=
  w532403.w326889 _ (w887250 Ω P hE) s

theorem w600818 (w : w178017) {ι : Type} [Fintype ι] [DecidableEq ι] {Γ : σ × ι → Type}
    {Z : ∀ k, w131897 → Γ k} (w512847 : w380137 Z) (u : σ × ι → w.A.M.F)
    (hu : ∀ k, (u k).v463997 = 0 ∧ v050344 (Z k) (u k)) :
    w381257 Finset.univ u = w381257 Finset.univ fun i => w381257 Finset.univ fun α => u (α, i) := by
  obtain ⟨K, hK, hmem, -⟩ := w525773 w512847 (x := u) fun k => ⟨w755866 w.A.prod (hu k).1, (hu k).2⟩
  exact w279415 hK u hmem


theorem w750984 (hH : w416668) : ∃ c : ℕ, ∀ (w : w178017), w595660 w.A →
    ∀ (sc : w816080) (g : w566519), w111917 c sc g →
    ∀ (σ : Type) [Fintype σ] [DecidableEq σ], (Fintype.card σ : ℝ) ≤ sc.T →
    ∀ (S : σ → v088177 g), (∀ α i, (S α).f i ≤ sc.n) → ∀ (hi : σ → ℝ), (∀ α, (S α).w098372 (hi α)) →
    ∀ (q : σ → ℕ) [∀ α, NeZero (q α)] (z : ℝ), (∀ α, sc.Y ^ sc.n * (g.β * sc.T) ^ c ≤ q α) →
      (∀ α, Real.log (q α) ≤ z) → z ≤ sc.T →
    ∀ (J : ∀ α, w.w514595 sc (q α) (S α).w321324) (R D ε' ζ : ℝ), 1 ≤ R →
      (∀ X : ∀ α, w131897 → ZMod (q α), w369767 (fun ω α => X α ω) →
        ∃ y₀, IsRat w.d y₀ R D ∧ dist y₀ (w.v377735 J X) ≤ ε') →
      (∀ X : ∀ α, w131897 → ZMod (q α), w369767 (fun ω α => X α ω) → w225675 (w.v377735 J X) ≤ ζ) →
    ∀ (Ω : σ → ℕ), (∀ α, 1 ≤ Ω α) → (∀ α, sc.T ^ c ≤ Ω α) → (∀ α, (Ω α : ℝ) * sc.T ^ c ≤ q α) →
    ∀ (Ps : Finset Nat.Primes), (∀ P ∈ Ps, (P : ℝ) ≤ sc.T) →
    ∀ (s : σ → Nat.Primes → ℝ) (w282358 : Nat.Primes → ℝ),
      (∀ α P, s α P = 0 ∨ g.β / sc.T ≤ s α P ∧ s α P ≤ g.β * sc.T) → (∀ α P, s α P ≤ w282358 P) →
      (∀ P, 0 ≤ w282358 P) → (∀ P, w282358 P ≤ g.β * sc.T) →
    ∀ (N : ℕ), 1 ≤ N → ∀ δ : ℝ, 0 < δ → δ ≤ 1 →
    ∀ X : ∀ k : σ × Fin N, w131897 → ZMod (q k.1), w369767 (fun ω k => X k ω) →
    ∀ ν : v746865.v001272 w.A, ν.supp = Ps →
      (∀ P ∈ Ps, ν.n P = (w.A.pl P).v885041 (w381257 Finset.univ fun k : σ × Fin N =>
        (s k.1 P).toNNReal • w851296 w.A.tow058570
          (fun ω => (((X k ω).val : ZMod (P : ℕ)), (X k ω).val / Ω k.1)))) →
    ∃ y : w.A.M.F, IsRat w.d y (2 * (N * (R + 2)))
        (N * D + N * 2000 * (N * (R + 2)) * Real.log (2 * (N * (R + 2)) / δ)) ∧
      dist y (w.v377735 (fun k : σ × Fin N => J k.1) X) ≤ √N * ε' + 4 * N * δ ∧
      w.d.w664959 ν y ≤ N * D - ∑ P ∈ Ps, Real.log P *
        (N * (∑ α, ((S α).w464261 (hi α) (s α P) P - g.β / (2 * sc.T)) -
            ε' * (10 * w282358 P * √(Fintype.card σ * z))) -
          (√N * (ζ + ε') + 16 * N ^ 2 * δ) * (10 * w282358 P * √(Fintype.card σ * z))) +
        N * 2000 * (N * (R + 2)) * Real.log (2 * (N * (R + 2)) / δ) := by
  obtain ⟨c₀, w095606⟩ := w061564 hH (w381272 hH)
  refine ⟨c₀, ?_⟩
  intro w hI sc g w080981 σ _ _ w940100 S w430589 hi w473158 q _ z hq hqz w650175 J R D ε' ζ hR1 w852486 hζ Ω w225238 w903043 w490497
    Ps w977467 s w282358 hs w630804 w631381 w312512 N hN1 δ hδ hδ1 X hU ν hνs w847432
  have w483633 : ∀ α, Real.log (((fun _ : σ => (1 : ℕ)) α : ℕ) : ℝ) ≤ z := by
    intro α
    have w094685 : (1 : ℝ) ≤ q α := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne _)
    simp only [Nat.cast_one, Real.log_one]
    exact le_trans (Real.log_nonneg w094685) (hqz α)
  let w672854 : (w131897 → ∀ α, ZMod (q α)) → w.A.M.F := fun E => w.v377735 J fun α ω => E ω α
  let tt : Nat.Primes → (w131897 → (∀ α, ZMod (q α)) × (∀ _ : σ, Fin 1)) → w.A.M.F := fun P E =>
    w883580.w392675 w.A.tow058570 (fun α ω => w415289 (v := fun _ => 1) Ω (P : ℕ) α (E ω))
      fun α => (s α P).toNNReal
  let γ : Nat.Primes → ℝ := fun P => ∑ α, ((S α).w464261 (hi α) (s α P) P - g.β / (2 * sc.T))
  let ϱ : Nat.Primes → ℝ := fun P => 10 * w282358 P * Real.sqrt (Fintype.card σ * z)
  have w036682 : ∀ P : Nat.Primes, ∃ (Θ : Type) (_ : Fintype Θ) (_ : Nonempty Θ) (r : (w131897 → Θ) → w.A.M.F),
      Eqv r ∧ (∀ G, w369767 G → (r G).v463997 = 0) ∧ (P ∈ Ps → ∀ (E : w131897 → ∀ α, ZMod (q α))
        (E' : w131897 → ∀ _ : σ, Fin 1) (G : w131897 → Θ), w369767 (v908891 (v908891 E E') G) →
        γ P ≤ (w.A.pl P).b (w672854 E) ((w.A.pl P).v885041 (tt P (v908891 E E') ⊞₂ r G)) ∧
        w225675 (tt P (v908891 E E') ⊞₂ r G) ≤ ϱ P ∧ w225675 (r G) ≤ ϱ P) := by
    intro P
    by_cases hP : P ∈ Ps
    · obtain ⟨Θ, w674330, w399631, r, hr, hr0, hm⟩ := w095606 w sc g w080981 σ w940100 S w430589 hi w473158 q z hq hqz w650175 J Ω w225238
        w903043 w490497 P (w977467 P hP) (fun α => s α P) (w282358 P) (fun α => hs α P) (fun α => w630804 α P) (w631381 P)
        (w312512 P) (fun _ => 1) w483633
      exact ⟨Θ, w674330, w399631, r, hr, hr0, fun _ E E' G hG => hm (fun α ω => E ω α) (fun α ω => E' ω α) G hG⟩
    · have hP2 : ((⟨2, Nat.prime_two⟩ : Nat.Primes) : ℝ) ≤ sc.T := by
        show ((2 : ℕ) : ℝ) ≤ sc.T
        norm_num
        linarith [sc.w487912]
      obtain ⟨Θ, w674330, w399631, r, hr, hr0, -⟩ := w095606 w sc g w080981 σ w940100 S w430589 hi w473158 q z hq hqz w650175 J Ω w225238
        w903043 w490497 ⟨2, Nat.prime_two⟩ hP2 (fun α => s α P) (w282358 P) (fun α => hs α P) (fun α => w630804 α P)
        (w631381 P) (w312512 P) (fun _ => 1) w483633
      exact ⟨Θ, w674330, w399631, r, hr, hr0, fun h => absurd h hP⟩
  choose Θ w768789 iN r hr hr0 hm using w036682
  let _ : ∀ P, Fintype (Θ P) := w768789
  have _ : ∀ P, Nonempty (Θ P) := iN
  let w220291 : Fin N → w131897 → ∀ α, ZMod (q α) := fun i ω α => X (α, i) ω
  let w287636 : Fin N → w131897 → ∀ _ : σ, Fin 1 := fun _ _ _ => 0
  let w240417 : (∀ k : σ × Fin N, ZMod (q k.1)) ≃ (Fin N → (∀ α, ZMod (q α)) × (∀ _ : σ, Fin 1)) :=
    { toFun := fun f i => (fun α => f (α, i), fun _ => 0)
      invFun := fun F k => (F k.2).1 k.1
      left_inv := fun _ => rfl
      right_inv := fun F => funext fun i => Prod.ext rfl (funext fun _ => Subsingleton.elim _ _) }
  have hUs : w369767 fun ω i => (w220291 i ω, w287636 i ω) := w063112.w523873 hU w240417
  have w399732 := (w834876 (E := fun k ω => X k ω)).mp hU
  have w123109 : ∀ k, w369767 (X k) := w399732.1
  have w247376 : ∀ P ∈ Ps, ν.n P = (w.A.pl P).v885041 (w381257 Finset.univ fun i => tt P (v908891 (w220291 i) (w287636 i))) := by
    intro P hP
    have hreg := w600818 w w399732.2 (fun k : σ × Fin N => (s k.1 P).toNNReal •
      w851296 w.A.tow058570 (fun ω => (((X k ω).val : ZMod (P : ℕ)), (X k ω).val / Ω k.1))) fun k =>
        ⟨((w690848 (A := w.A) ((w399732.1 k).1.comp
          fun x : ZMod (q k.1) => ((x.val : ZMod (P : ℕ)), x.val / Ω k.1))).smul _).w745794,
        (w140289 _).1.smul _ _ ((w866599 ((w399732.1 k).1.comp
          fun x : ZMod (q k.1) => ((x.val : ZMod (P : ℕ)), x.val / Ω k.1))).mono fun ω ω' e =>
            congrArg (fun x : ZMod (q k.1) => ((x.val : ZMod (P : ℕ)), x.val / Ω k.1)) e)⟩
    have w660186 : ∀ i, (w381257 Finset.univ fun α => (s α P).toNNReal • w851296 w.A.tow058570
        (fun ω => (((X (α, i) ω).val : ZMod (P : ℕ)), (X (α, i) ω).val / Ω α))) =
        tt P (v908891 (w220291 i) (w287636 i)) := by
      intro i
      show _ = w381257 Finset.univ fun α => (s α P).toNNReal • w851296 w.A.tow058570
        (fun ω => w415289 (v := fun _ => 1) Ω (P : ℕ) α (w220291 i ω, w287636 i ω))
      congr 1
      funext α
      congr 1
      apply w715882
      all_goals intro ω ω' e
      all_goals first
        | (have e1 : ((X (α, i) ω).val : ZMod (P : ℕ)) = ((X (α, i) ω').val : ZMod (P : ℕ)) :=
              congrArg (fun t : ZMod (P : ℕ) × ℕ × Fin 1 => t.1) e
           have e2 : (X (α, i) ω).val / Ω α = (X (α, i) ω').val / Ω α :=
              congrArg (fun t : ZMod (P : ℕ) × ℕ × Fin 1 => t.2.1) e
           exact Prod.ext e1 e2)
        | (have e1 : ((X (α, i) ω).val : ZMod (P : ℕ)) = ((X (α, i) ω').val : ZMod (P : ℕ)) :=
              congrArg (fun t : ZMod (P : ℕ) × ℕ => t.1) e
           have e2 : (X (α, i) ω).val / Ω α = (X (α, i) ω').val / Ω α :=
              congrArg (fun t : ZMod (P : ℕ) × ℕ => t.2) e
           exact Prod.ext e1 (Prod.ext e2 (Subsingleton.elim _ _)))
    rw [w847432 P hP, hreg]
    congr 1
    exact congrArg (w381257 Finset.univ) (funext w660186)
  have w363308 : w.v377735 (fun k : σ × Fin N => J k.1) X = w381257 Finset.univ fun i => w672854 (w220291 i) :=
    w600818 w w399732.2 _ fun k => ⟨(J k.1).mean (X k) (w123109 k), (J k.1).fix (X k) (w123109 k)⟩
  have w913280 : Eqv w672854 := by
    intro g' E hE
    show g' • w381257 Finset.univ _ = w381257 Finset.univ _
    rw [w093033]
    congr 1
    funext α
    rw [(J α).eqv g' (fun ω => E ω α) ((w834876 (E := fun α ω => E ω α)).mp hE |>.1 α)]
    rfl
  have w608411 : ∀ E, w369767 E → (w672854 E).v463997 = 0 := fun E hE =>
    w.w648343 Finset.univ _ fun α _ => (J α).mean _ ((w834876 (E := fun α ω => E ω α)).mp hE |>.1 α)
  obtain ⟨y, hy1, hy2, w722886⟩ := v467792 w hI Θ Ps w672854 w913280 w608411 (R := R) (D := D) (ε' := ε') (ζ := ζ) (δ := δ)
    hR1 hδ hδ1 (fun E hE => w852486 (fun α ω => E ω α) hE) (fun E hE => hζ (fun α ω => E ω α) hE) tt
    (fun P => w173358 w.A Ω P _) (fun P E hE => w195638 w.A Ω P _ hE) r hr hr0 γ ϱ
    (fun P hP E E' G hG => (hm P hP E E' G hG).1) (fun P hP E E' G hG => (hm P hP E E' G hG).2) hN1 w220291 w287636
    hUs ν hνs w247376
  refine ⟨y, hy1, ?_, w722886⟩
  rw [w363308]
  exact hy2

end w920300.w593375.w276183
