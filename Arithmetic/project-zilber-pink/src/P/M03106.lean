module
public import P.M63690
public import P.M67958
public import P.M47067

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace w883580
open w357961 w357961.w080701 w357961.w903466 w357961.w080701.w063112

def w306082 {σ : Type} (P n : ℕ) (v : σ → ℕ) : (Fin n × σ) ⊕ σ → Type := Sum.elim (fun _ => ZMod P) fun α => ZMod (v α)

instance w842587 {σ : Type} (P n : ℕ) (v : σ → ℕ) [NeZero P] [∀ α, NeZero (v α)] :
    ∀ i, Fintype (w306082 P n v i)
  | .inl _ => (inferInstance : Fintype (ZMod P))
  | .inr α => (inferInstance : Fintype (ZMod (v α)))

def w948005 {σ : Type} {q : σ → ℕ} (P n : ℕ) (Ω v : σ → ℕ) (X : ∀ α, w131897 → ZMod (q α))
    (w654877 : w131897 → Fin n → σ → ZMod P) : ∀ i, w131897 → w306082 P n v i
  | .inl (k, α) => fun ω => w398963 P (w136914 (X α)) ω + w654877 ω k α
  | .inr α => w659160 (Ω α) (v α) (X α)

theorem w967186 {q Ω v : ℕ} [NeZero q] [NeZero v] (hq : q = Ω * v) {X : w131897 → ZMod q} (hX : w369767 X) :
    w369767 (w659160 Ω v X) := by
  show w369767 ((fun x : ZMod q => (((x.val / Ω : ℕ)) : ZMod v)) ∘ X)
  exact hX.comp (w051718 hq)

theorem w078344 {σ : Type} [Fintype σ] [DecidableEq σ] {q Ω v : σ → ℕ} [∀ α, NeZero (q α)]
    [∀ α, NeZero (v α)] (hq : ∀ α, q α = Ω α * v α) {X : ∀ α, w131897 → ZMod (q α)} (hX : w369767 fun ω α => X α ω) :
    w369767 fun ω α => w659160 (Ω α) (v α) (X α) ω := by
  show w369767 ((fun (x : ∀ α, ZMod (q α)) α => ((((x α).val / Ω α : ℕ)) : ZMod (v α))) ∘ fun ω α => X α ω)
  exact hX.comp (w161426 (f := fun α (x : ZMod (q α)) => (((x.val / Ω α : ℕ)) : ZMod (v α)))
    fun α => w051718 (hq α))

theorem w819503 {q P : ℕ} [NeZero q] {X : w131897 → ZMod q} (hX : w369767 X) {w847231 : w131897 → ℤ}
    (hW : ∀ ω, 0 ≤ w847231 ω ∧ w847231 ω < P) :
    v780494 (fun ω => w398963 P (w136914 (v156606 X w847231)) ω ≠ w398963 P (w136914 X) ω + (w847231 ω : ZMod P)) ≤ (P : ℝ) / q := by
  have key : ∀ ω, ¬ (q < (X ω).val + P) → w398963 P (w136914 (v156606 X w847231)) ω = w398963 P (w136914 X) ω + (w847231 ω : ZMod P) := by
    intro ω hω
    obtain ⟨h0, h1⟩ := hW ω
    obtain ⟨w, hw⟩ := Int.eq_ofNat_of_zero_le h0
    have hwP : w < P := by rw [hw] at h1; exact_mod_cast h1
    have hlt : (X ω).val + w < q := by omega
    have w107972 : (X ω + ((w : ℤ) : ZMod q)).val = (X ω).val + w := by
      rw [Int.cast_natCast, ZMod.val_add, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega : w < q),
        Nat.mod_eq_of_lt hlt]
    simp only [w398963, w136914, v156606, hw, w107972]
    push_cast
    try ring
  have hcard : (Finset.univ.filter (fun c : ZMod q => q < c.val + P)).card ≤ P := by
    have h := Finset.card_le_card_of_injOn (s := Finset.univ.filter (fun c : ZMod q => q < c.val + P))
      (t := Finset.Ico (q - P) q) (fun c => c.val) (fun c hc => by
        simp at hc ⊢
        exact ⟨by omega, ZMod.val_lt c⟩) (fun a _ b _ h => ZMod.val_injective q h)
    rw [Nat.card_Ico] at h
    exact h.trans (by omega)
  calc v780494 (fun ω => w398963 P (w136914 (v156606 X w847231)) ω ≠ w398963 P (w136914 X) ω + (w847231 ω : ZMod P))
      ≤ v780494 (fun ω => q < (X ω).val + P) := v724198.w344807 fun ω hω => by
        by_contra h
        exact hω (key ω h)
    _ = ∑ c ∈ Finset.univ.filter (fun c : ZMod q => q < c.val + P), v780494 (fun ω => X ω = c) := by
        convert w744597 hX.1 (fun c : ZMod q => q < c.val + P) (fun ω => Finset.mem_univ _) using 2
        ext c
        simp
    _ = (Finset.univ.filter (fun c : ZMod q => q < c.val + P)).card * (1 / (q : ℝ)) := by
        rw [Finset.sum_congr rfl (fun c _ => hX.2 c), Finset.sum_const, nsmul_eq_mul, ZMod.card]
    _ ≤ P * (1 / (q : ℝ)) := by
        gcongr
    _ = P / q := by ring

theorem w493543 {σ : Type} [Fintype σ] [DecidableEq σ] {q : σ → ℕ} [∀ α, NeZero (q α)] {P n : ℕ}
    [NeZero P] {X : ∀ α, w131897 → ZMod (q α)} (hX : w369767 fun ω α => X α ω) {w654877 : w131897 → Fin n → σ → ZMod P}
    (hi : Indep (fun ω α => X α ω) w654877) (k : Fin n) :
    ∃ g : w328301, (∀ α, w205776 g (X α) = v156606 (X α) fun ω => ((w654877 ω k α).val : ℤ)) ∧ w205776 g w654877 = w654877 := by
  obtain ⟨g, hg1, hg2⟩ := w707265 hX hi
    (fun w => Equiv.addRight (fun α => ((((w k α).val : ℤ)) : ZMod (q α))))
  refine ⟨g, fun α => ?_, hg2⟩
  funext ω
  exact congrFun (congrFun hg1 ω) α

theorem w287373 {σ : Type} [Fintype σ] [DecidableEq σ] {q : σ → ℕ} [∀ α, NeZero (q α)] {P n : ℕ}
    [NeZero P] {X : ∀ α, w131897 → ZMod (q α)} {w654877 : w131897 → Fin n → σ → ZMod P}
    (h : w369767 (v908891 (fun ω α => X α ω) w654877)) : w380137 fun α => v908891 (X α) fun ω k => w654877 ω k α := by
  let e : ((∀ α, ZMod (q α)) × (Fin n → σ → ZMod P)) ≃ ∀ α, ZMod (q α) × (Fin n → ZMod P) :=
    { toFun := fun p α => (p.1 α, fun k => p.2 k α)
      invFun := fun y => (fun α => (y α).1, fun k α => (y α).2 k)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hu : w369767 fun ω α => (X α ω, fun k => w654877 ω k α) := w523873 h e
  exact (w834876.mp hu).2

theorem w512941 {σ : Type} [Fintype σ] [DecidableEq σ] {q Ω v : σ → ℕ} [∀ α, NeZero (q α)] (P : ℕ)
    {X : ∀ α, w131897 → ZMod (q α)} (hX : w369767 fun ω α => X α ω) :
    w380137 fun α => v908891 (w398963 P (w136914 (X α))) (w659160 (Ω α) (v α) (X α)) := by
  exact w908958 (w834876.mp hX).2
    (fun α (x : ZMod (q α)) => ((((x.val : ℤ)) : ZMod P), (((x.val / Ω α : ℕ)) : ZMod (v α))))

theorem w935594 {σ : Type} [Fintype σ] [DecidableEq σ] {q Ω v : σ → ℕ} [∀ α, NeZero (q α)]
    [∀ α, NeZero (v α)] (hq : ∀ α, q α = Ω α * v α) {P n : ℕ} [NeZero P] {X : ∀ α, w131897 → ZMod (q α)}
    {w654877 : w131897 → Fin n → σ → ZMod P} (h : w369767 (v908891 (fun ω α => X α ω) w654877)) :
    w380137 (w948005 P n Ω v X w654877) ∧ (∀ k α, w369767 (w948005 P n Ω v X w654877 (.inl (k, α)))) ∧
      ∀ α, w369767 (w948005 P n Ω v X w654877 (.inr α)) := by
  have w815779 : w369767 fun ω α => X α ω := w812984 h
  let S : ((∀ α, ZMod (q α)) × (Fin n → σ → ZMod P)) ≃ ((∀ α, ZMod (q α)) × (Fin n → σ → ZMod P)) :=
    { toFun := fun p => (p.1, fun k α => (((p.1 α).val : ℤ) : ZMod P) + p.2 k α)
      invFun := fun p => (p.1, fun k α => p.2 k α - (((p.1 α).val : ℤ) : ZMod P))
      left_inv := fun p => Prod.ext rfl (funext fun k => funext fun α => by simp)
      right_inv := fun p => Prod.ext rfl (funext fun k => funext fun α => by simp) }
  have h1 : w369767 (v908891 (fun ω α => X α ω) fun ω k α => w398963 P (w136914 (X α)) ω + w654877 ω k α) := w523873 h S
  obtain ⟨-, hU, w418712⟩ := w250976.mp h1
  have hD := w078344 hq w815779
  have w859272 : Indep (fun ω α => w659160 (Ω α) (v α) (X α) ω)
      (fun ω k α => w398963 P (w136914 (X α)) ω + w654877 ω k α) :=
    w418712.mono (fun ω ω' hω => funext fun α => by
      have hα := congrFun hω α
      simp only at hα
      simp only [w659160, hα]) (w656511 _)
  have h2 := w250976.mpr ⟨hD, hU, w859272⟩
  let R : ((∀ α, ZMod (v α)) × (Fin n → σ → ZMod P)) ≃ ∀ i, w306082 P n v i :=
    { toFun := fun p i => match i with
        | .inl (k, α) => p.2 k α
        | .inr α => p.1 α
      invFun := fun y => (fun α => y (.inr α), fun k α => y (.inl (k, α)))
      left_inv := fun _ => rfl
      right_inv := fun y => by
        funext i
        rcases i with ⟨k, α⟩ | α <;> rfl }
  have h3 := w523873 h2 R
  have e : (fun ω i => w948005 P n Ω v X w654877 i ω) = fun ω => R (v908891 (fun ω α => w659160 (Ω α) (v α) (X α) ω)
      (fun ω k α => w398963 P (w136914 (X α)) ω + w654877 ω k α) ω) := by
    funext ω i
    rcases i with ⟨k, α⟩ | α <;> rfl
  have h4 : w369767 fun ω i => w948005 P n Ω v X w654877 i ω := by
    rw [e]
    exact h3
  obtain ⟨hu, hind⟩ := w834876.mp h4
  exact ⟨hind, fun k α => hu (.inl (k, α)), fun α => hu (.inr α)⟩

theorem w380137.w318014 {σ : Type} [Fintype σ] {Γ Δ : σ → Type} {Z : ∀ α, w131897 → Γ α} {Y : ∀ α, w131897 → Δ α}
    (h : w380137 Z) (hY : ∀ α, w704569 (Y α) (Z α)) : w380137 Y := by
  obtain ⟨g, I, hd, hI⟩ := h.w731748
  have hloc : ∀ α, Loc (Y α) := fun α => (h.1 α).w966344 (hY α)
  have h1 : w380137 fun α => w205776 g (Y α) := by
    refine w902886 (I := I) (fun α => ?_) hd
    exact w366782 (hI α) (fun ω ω' hω => hY α _ _ hω)
  refine ⟨hloc, fun c => ?_⟩
  have key := h1.2 c
  have w000881 : Loc fun ω => ∀ α, Y α ω = c α := (Loc.v361912 hloc).comp (fun y : ∀ α, Δ α => ∀ α, y α = c α)
  rw [show (fun ω => ∀ α, w205776 g (Y α) ω = c α) = w205776 g (fun ω => ∀ α, Y α ω = c α) from rfl,
    w428642 g w000881] at key
  rw [key]
  refine Finset.prod_congr rfl fun α _ => ?_
  rw [show (fun ω => w205776 g (Y α) ω = c α) = w205776 g (fun ω => Y α ω = c α) from rfl]
  exact w428642 g (show Loc fun ω => Y α ω = c α from (hloc α).comp (fun y => y = c α))

theorem w340130 {Γ : Type} [Fintype Γ] {Z : w131897 → Γ} (h : Loc Z) : H Z ≤ Real.log (Fintype.card Γ) := by
  obtain ⟨I, hI⟩ := h
  rw [w507745 hI]
  exact w932335.w340130 _

theorem w462376 {K : Type} [Field K] (W : w058570 K) {P n : ℕ} [NeZero P] {w689164 : w131897 → Fin n → ZMod P}
    (hW : w369767 w689164) {E : w131897 → ZMod P} (hE : Loc E) (hi : Indep w689164 E) :
    ((n : ℝ) - 2) * Real.log P ≤ w530770 (w851296 W w689164) (w851296 W fun ω k => E ω + w689164 ω k) := by
  have w011886 : 0 ≤ Real.log P :=
    Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne P))
  have w388665 : w369767 fun ω k => E ω + w689164 ω k := (Indep.w381272 hW hi fun z => Equiv.addLeft fun _ : Fin n => z).1
  have w676101 : Loc w689164 := hW.1
  have w396579 : Loc fun ω k => E ω + w689164 ω k := w388665.1
  have w520568 : H w689164 = n * Real.log P := by rw [hW.H]; simp [Real.log_pow]
  have w110671 : H (fun ω k => E ω + w689164 ω k) = n * Real.log P := by rw [w388665.H]; simp [Real.log_pow]
  have w815617 : H E ≤ Real.log P := by simpa [ZMod.card] using w340130 hE
  have hHp : H (v908891 w689164 fun ω k => E ω + w689164 ω k) ≤ n * Real.log P + Real.log P := by
    calc H (v908891 w689164 fun ω k => E ω + w689164 ω k) ≤ H (v908891 w689164 E) :=
          w899499 (w676101.v908891 hE) (fun ω ω' hω => by
            simp only [v908891, Prod.mk.injEq] at hω ⊢
            refine ⟨hω.1, ?_⟩
            rw [hω.1, hω.2])
      _ = H w689164 + H E := hi.H
      _ ≤ n * Real.log P + Real.log P := by rw [w520568]; linarith
  have hd := w626059 (W := W) w676101 w396579
  have w469865 : dist (w851296 W w689164) (w851296 W fun ω k => E ω + w689164 ω k) ≤ 2 * √(Real.log P) := by
    refine hd.trans ?_
    have a1 := Real.sqrt_le_sqrt (show H (v908891 w689164 fun ω k => E ω + w689164 ω k) - H (fun ω k => E ω + w689164 ω k) ≤
      Real.log P by linarith)
    have a2 := Real.sqrt_le_sqrt (show H (v908891 w689164 fun ω k => E ω + w689164 ω k) - H w689164 ≤ Real.log P by linarith)
    linarith
  have hsq : dist (w851296 W w689164) (w851296 W fun ω k => E ω + w689164 ω k) ^ 2 ≤ 4 * Real.log P := by
    calc _ ≤ (2 * √(Real.log P)) ^ 2 := pow_le_pow_left₀ dist_nonneg w469865 2
      _ = 4 * Real.log P := by rw [mul_pow, Real.sq_sqrt w011886]; ring
  have hip : w530770 (w851296 W w689164) (w851296 W fun ω k => E ω + w689164 ω k) = (w225675 (w851296 W w689164) ^ 2 +
      w225675 (w851296 W fun ω k => E ω + w689164 ω k) ^ 2 - dist (w851296 W w689164) (w851296 W fun ω k => E ω + w689164 ω k) ^ 2) / 2 := rfl
  rw [hip, w761826 w676101, w761826 w396579, w520568, w110671]
  linarith

end w883580
