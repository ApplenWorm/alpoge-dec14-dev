module
public import P.M37236
public import P.M84506
public import P.M44968
public import P.M77547
public import P.M54255

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w883580.Field.v690086.v893965
open w357961 w357961.w080701 w357961.w560388 w903466 v767560 w904492 w883580.Cone w883580.w957514 w883580.w154282

variable {p : ℕ} [Fact p.Prime]

theorem w532047 (W : w630197 p) {n : ℕ} {I₀ : Finset v642603} {w651553 w479881 : w131897 → ZMod (p ^ n)}
    (w943045 : w369767 (v908891 w651553 w479881)) {ρ' : Type} [Fintype ρ'] [Nonempty ρ'] [DecidableEq ρ']
    (φ : ((m : I₀) → Fin (w855532.size (m : v642603))) → ZMod (p ^ (n + 1)) × ZMod (p ^ n) × ρ' × ρ')
    {w161820 : Set ((m : I₀) → Fin (w855532.size (m : v642603)))} (hφ : Set.InjOn φ w161820)
    (hc : Fintype.card (ZMod (p ^ (n + 1)) × ZMod (p ^ n) × ρ' × ρ') ≤
      Fintype.card ((m : I₀) → Fin (w855532.size (m : v642603))))
    (ℓ w336998 : ((m : I₀) → Fin (w855532.size (m : v642603))) → ℤ) (dec : ZMod (p ^ (n + 1)) × ρ' → ℤ)
    (w554030 : Function.Injective dec) (hℓ : ∀ x ∈ w161820, ℓ x = dec ((φ x).1, (φ x).2.2.1))
    (w534591 : ∀ x ∈ w161820, w336998 x = dec ((φ x).1 + (p : ZMod (p ^ (n + 1))) * (((φ x).2.1.val : ℕ) : ZMod (p ^ (n + 1))),
      (φ x).2.2.2))
    (v : ℤ) {τ₀ : ℝ} (w242663 : 0 ≤ τ₀)
    (w441161 : v780494 (fun o => (w651553 o, w479881 o) ≠ ((((φ (w886509 I₀ o)).1.val : ℕ) : ZMod (p ^ n)) -
      (v : ZMod (p ^ n)) * (φ (w886509 I₀ o)).2.1, (φ (w886509 I₀ o)).2.1)) ≤ 2 * τ₀)
    (hτ : 4 * τ₀ + 2 * v780494 (fun o => w886509 I₀ o ∉ w161820) ≤ 1) :
    Nonempty (w739071 W n v w651553 w479881 I₀ (fun o => ℓ (w886509 I₀ o)) (fun o => w336998 (w886509 I₀ o))
      (2 * w001460 (4 * τ₀ + 2 * v780494 (fun o => w886509 I₀ o ∉ w161820))
        (Real.log (Fintype.card ((m : I₀) → Fin (w855532.size (m : v642603)))) + 2))) := by
  classical
  have hpp : p.Prime := Fact.out
  haveI : NeZero p := ⟨hpp.ne_zero⟩
  haveI : Nonempty ((m : I₀) → Fin (w855532.size (m : v642603))) := by
    refine Fintype.card_pos_iff.mp (lt_of_lt_of_le Fintype.card_pos hc)
  let G : (ZMod (p ^ n) × ZMod (p ^ n)) × (ZMod p × ρ' × ρ') → ZMod (p ^ (n + 1)) × ZMod (p ^ n) × ρ' × ρ' :=
    fun t => (w791235 p n t.1.1 t.2.1, t.1.2, t.2.2.1, t.2.2.2)
  have hG : Function.Bijective G := by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨?_, ?_⟩
    · rintro ⟨⟨x, y⟩, d, r, r'⟩ ⟨⟨x₂, y₂⟩, d₂, r₂, r₂'⟩ h
      simp only [G, Prod.mk.injEq] at h
      obtain ⟨h1, h2, h3, h4⟩ := h
      have k := w251645 (p := p) (n := n)
        (show (fun w868890 : ZMod (p ^ n) × ZMod p => w791235 p n w868890.1 w868890.2) (x, d) =
          (fun w868890 : ZMod (p ^ n) × ZMod p => w791235 p n w868890.1 w868890.2) (x₂, d₂) from h1)
      simp only [Prod.mk.injEq] at k
      obtain ⟨rfl, rfl⟩ := k
      subst h2 h3 h4
      rfl
    · simp only [Fintype.card_prod, ZMod.card]
      ring
  let w659517 := Equiv.ofBijective G hG
  obtain ⟨V, w885043⟩ : ∃ V : w131897 → (ZMod (p ^ n) × ZMod (p ^ n)) × (ZMod p × ρ' × ρ'),
      V = fun o => w659517.symm (φ (w886509 I₀ o)) := ⟨_, rfl⟩
  have w148780 : ∀ o, G (V o) = φ (w886509 I₀ o) := by
    intro o
    rw [w885043]
    exact Equiv.ofBijective_apply_symm_apply G hG _
  have hc' : Fintype.card ((ZMod (p ^ n) × ZMod (p ^ n)) × (ZMod p × ρ' × ρ')) ≤
      Fintype.card ((m : I₀) → Fin (w855532.size (m : v642603))) := by
    rw [Fintype.card_congr w659517]
    exact hc
  have w451795 : ∀ A : Finset ((ZMod (p ^ n) × ZMod (p ^ n)) × (ZMod p × ρ' × ρ')),
      v780494 (fun o => V o ∈ A) ≤ A.card / Fintype.card ((ZMod (p ^ n) × ZMod (p ^ n)) × (ZMod p × ρ' × ρ')) +
        v780494 (fun o => w886509 I₀ o ∉ w161820) := by
    intro A
    rw [w885043]
    exact w387578 (w824000 I₀) (fun x => w659517.symm (φ x)) (w659517.symm.injective.comp_injOn hφ) hc' A
  have w455506 : Loc V := by
    rw [w885043]
    exact (w063112.w977788 I₀).comp fun x => w659517.symm (φ x)
  have w093352 : w369767 fun o => (w651553 o + (v : ZMod (p ^ n)) * w479881 o, w479881 o) :=
    w063112.w523873 w943045
      ⟨fun w085426 => (w085426.1 + (v : ZMod (p ^ n)) * w085426.2, w085426.2), fun w085426 => (w085426.1 - (v : ZMod (p ^ n)) * w085426.2, w085426.2),
        fun w085426 => by simp, fun w085426 => by simp⟩
  have h0 : v780494 (fun o => (w651553 o + (v : ZMod (p ^ n)) * w479881 o, w479881 o) ≠ (V o).1) ≤ 2 * τ₀ := by
    refine le_trans (v724198.w344807 ?_) w441161
    intro o w713276 heq
    apply w713276
    rw [Prod.mk.injEq] at heq
    obtain ⟨ha, hb⟩ := heq
    have g1 : (φ (w886509 I₀ o)).1 = w791235 p n (V o).1.1 (V o).2.1 := (congrArg Prod.fst (w148780 o)).symm
    have g2 : (φ (w886509 I₀ o)).2.1 = (V o).1.2 := (congrArg (fun t => t.2.1) (w148780 o)).symm
    refine Prod.ext ?_ ?_
    · show w651553 o + (v : ZMod (p ^ n)) * w479881 o = (V o).1.1
      rw [ha, hb, g1, w720569]
      ring
    · show w479881 o = (V o).1.2
      rw [hb, g2]
  obtain ⟨Z, w512847, w259312⟩ := w681081 w455506 w451795 w093352 h0
  obtain ⟨e, he, w278394⟩ := w264918 (ZMod p) w512847.1
  have w072795 : w369767 (v908891 (v908891 (fun o => (w651553 o + (v : ZMod (p ^ n)) * w479881 o, w479881 o)) Z) e) :=
    w250976.2 ⟨w512847, he, w278394.symm⟩
  let F : ((ZMod (p ^ n) × ZMod (p ^ n)) × (ZMod p × ρ' × ρ')) × ZMod p →
      ZMod (p ^ (n + 1)) × ZMod (p ^ (n + 1)) × ρ' × ρ' :=
    fun t => (w791235 p n t.1.1.1 t.1.2.1, w791235 p n t.1.1.2 t.2, t.1.2.2.1, t.1.2.2.2)
  have hF : Function.Bijective F := by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨?_, ?_⟩
    · rintro ⟨⟨⟨x, y⟩, d, r, r'⟩, d'⟩ ⟨⟨⟨x₂, y₂⟩, d₂, r₂, r₂'⟩, d₂'⟩ h
      simp only [F, Prod.mk.injEq] at h
      obtain ⟨h1, h2, h3, h4⟩ := h
      have w456038 := w251645 (p := p) (n := n)
        (show (fun w868890 : ZMod (p ^ n) × ZMod p => w791235 p n w868890.1 w868890.2) (x, d) =
          (fun w868890 : ZMod (p ^ n) × ZMod p => w791235 p n w868890.1 w868890.2) (x₂, d₂) from h1)
      have w475049 := w251645 (p := p) (n := n)
        (show (fun w868890 : ZMod (p ^ n) × ZMod p => w791235 p n w868890.1 w868890.2) (y, d') =
          (fun w868890 : ZMod (p ^ n) × ZMod p => w791235 p n w868890.1 w868890.2) (y₂, d₂') from h2)
      simp only [Prod.mk.injEq] at w456038 w475049
      obtain ⟨rfl, rfl⟩ := w456038
      obtain ⟨rfl, rfl⟩ := w475049
      subst h3 h4
      rfl
    · simp only [Fintype.card_prod, ZMod.card]
      ring
  have w531711 := w063112.w523873 w072795 (Equiv.ofBijective F hF)
  have key : ∀ A : w131897 → Prop, (∀ o, (w651553 o + (v : ZMod (p ^ n)) * w479881 o, w479881 o) = (V o).1 → Z o = (V o).2 →
      w886509 I₀ o ∈ w161820 → ¬ A o) → v780494 A ≤ 4 * τ₀ + 2 * v780494 (fun o => w886509 I₀ o ∉ w161820) := by
    intro A hA
    have s1 : v780494 A ≤ v780494 (fun o => (w651553 o + (v : ZMod (p ^ n)) * w479881 o, w479881 o) ≠ (V o).1) +
        v780494 (fun o => Z o ≠ (V o).2 ∨ w886509 I₀ o ∉ w161820) := by
      refine v724198.w268309 ?_
      intro o h1 h2 w755786
      push_neg at h1 h2
      exact hA o h1 h2.1 h2.2 w755786
    have s2 : v780494 (fun o => Z o ≠ (V o).2 ∨ w886509 I₀ o ∉ w161820) ≤
        v780494 (fun o => Z o ≠ (V o).2) + v780494 (fun o => w886509 I₀ o ∉ w161820) := by
      refine v724198.w268309 ?_
      intro o h1 h2 h3
      exact h3.elim h1 h2
    linarith
  have w675132 : ∀ o, (w651553 o + (v : ZMod (p ^ n)) * w479881 o, w479881 o) = (V o).1 → Z o = (V o).2 →
      (w791235 p n (w651553 o + (v : ZMod (p ^ n)) * w479881 o) (Z o).1, w479881 o, (Z o).2.1, (Z o).2.2) =
        φ (w886509 I₀ o) := by
    intro o hA hB
    have hA1 : w651553 o + (v : ZMod (p ^ n)) * w479881 o = (V o).1.1 := congrArg Prod.fst hA
    have hA2 : w479881 o = (V o).1.2 := congrArg Prod.snd hA
    rw [hA1, hA2, hB]
    exact w148780 o
  have hτ' : 0 ≤ 4 * τ₀ + 2 * v780494 (fun o => w886509 I₀ o ∉ w161820) := by
    have := v724198.w814336 (fun o => w886509 I₀ o ∉ w161820)
    linarith
  have w463900 : ∀ k : ℕ, k ≤ Fintype.card ((m : I₀) → Fin (w855532.size (m : v642603))) →
      Real.log k ≤ Real.log (Fintype.card ((m : I₀) → Fin (w855532.size (m : v642603)))) + 2 := by
    intro k hk
    have w918091 : 0 ≤ Real.log (Fintype.card ((m : I₀) → Fin (w855532.size (m : v642603)))) :=
      Real.log_natCast_nonneg _
    rcases Nat.eq_zero_or_pos k with rfl | w532320
    · simp only [Nat.cast_zero, Real.log_zero]
      linarith
    · have := Real.log_le_log (by exact_mod_cast w532320) (Nat.cast_le.mpr hk)
      linarith
  have r₀ : ρ' := Classical.arbitrary ρ'
  have w132578 : Fintype.card (ZMod (p ^ (n + 1)) × ρ') ≤
      Fintype.card ((m : I₀) → Fin (w855532.size (m : v642603))) := by
    refine le_trans (Fintype.card_le_of_injective (fun a : ZMod (p ^ (n + 1)) × ρ' => (a.1, (0 : ZMod (p ^ n)),
      a.2, r₀)) ?_) hc
    intro a b h
    simp only [Prod.mk.injEq] at h
    exact Prod.ext h.1 h.2.2.1
  have w068793 : ∀ f : ((m : I₀) → Fin (w855532.size (m : v642603))) → ℤ,
      Real.log (Finset.univ.image f).card ≤
        Real.log (Fintype.card ((m : I₀) → Fin (w855532.size (m : v642603)))) + 2 :=
    fun f => w463900 _ (Finset.card_image_le.trans (by rw [Finset.card_univ]))
  refine ⟨{
    ρ := ρ'
    E₁ := fun o => w791235 p n (w651553 o + (v : ZMod (p ^ n)) * w479881 o) (Z o).1
    E₂ := fun o => w791235 p n (w479881 o) (e o)
    R := fun o => (Z o).2.1
    R' := fun o => (Z o).2.2
    w405995 := w531711
    w267359 := fun o => w720569 _ _
    w106113 := fun o => w720569 _ _
    w793806 := fun o o' h => congrArg ℓ h
    w520181 := fun o o' h => congrArg w336998 h
    w305471 := ?_
    w040689 := ?_
    w273388 := ?_ }⟩
  · refine w460648 W (show Loc fun o => ℓ (w886509 I₀ o) from (w063112.w977788 I₀).comp ℓ)
      (show Loc (v908891 (fun o => w791235 p n (w651553 o + (v : ZMod (p ^ n)) * w479881 o) (Z o).1) fun o => (Z o).2.1) from v724198.w863886 w072795.1 (v724198.w307206 ()) fun t _ => (w791235 p n t.1.1.1 t.1.2.1, t.1.2.2.1))
      dec (Function.invFun dec) (Finset.univ.image ℓ) Finset.univ
      (fun o => Finset.mem_image_of_mem ℓ (Finset.mem_univ _)) (fun _ => Finset.mem_univ _) hτ'
      (key _ ?_) (key _ ?_) (w068793 ℓ) (w463900 _ (by rw [Finset.card_univ]; exact w132578))
    · intro o hA hB hG w713276
      apply w713276
      rw [hℓ _ hG, ← w675132 o hA hB]
    · intro o hA hB hG w713276
      apply w713276
      have h1 : ℓ (w886509 I₀ o) = dec (w791235 p n (w651553 o + (v : ZMod (p ^ n)) * w479881 o) (Z o).1, (Z o).2.1) := by
        rw [hℓ _ hG, ← w675132 o hA hB]
      show _ = Function.invFun dec (ℓ (w886509 I₀ o))
      rw [h1, Function.leftInverse_invFun w554030]
  · refine w460648 W (show Loc fun o => w336998 (w886509 I₀ o) from (w063112.w977788 I₀).comp w336998)
      (show Loc (v908891 (fun o => w791235 p n (w651553 o + (v : ZMod (p ^ n)) * w479881 o) (Z o).1 +
        (p : ZMod (p ^ (n + 1))) * w791235 p n (w479881 o) (e o)) fun o => (Z o).2.2) from v724198.w863886 w072795.1 (v724198.w307206 ()) fun t _ => (w791235 p n t.1.1.1 t.1.2.1 +
        (p : ZMod (p ^ (n + 1))) * w791235 p n t.1.1.2 t.2, t.1.2.2.2))
      dec (Function.invFun dec) (Finset.univ.image w336998) Finset.univ
      (fun o => Finset.mem_image_of_mem w336998 (Finset.mem_univ _)) (fun _ => Finset.mem_univ _) hτ'
      (key _ ?_) (key _ ?_) (w068793 w336998) (w463900 _ (by rw [Finset.card_univ]; exact w132578))
    all_goals
      intro o hA hB hG
      have hm : (p : ZMod (p ^ (n + 1))) * w791235 p n (w479881 o) (e o) =
          (p : ZMod (p ^ (n + 1))) * (((w479881 o).val : ℕ) : ZMod (p ^ (n + 1))) := by
        rw [w599364 (Y := ((w479881 o).val : ℤ)) (by simp)]
        push_cast
        ring
      have h1 : w336998 (w886509 I₀ o) = dec (w791235 p n (w651553 o + (v : ZMod (p ^ n)) * w479881 o) (Z o).1 +
          (p : ZMod (p ^ (n + 1))) * w791235 p n (w479881 o) (e o), (Z o).2.2) := by
        rw [w534591 _ hG, ← w675132 o hA hB, hm]
      intro w713276
      apply w713276
    · exact h1
    · show _ = Function.invFun dec (w336998 (w886509 I₀ o))
      rw [h1, Function.leftInverse_invFun w554030]
  · refine w460648 W (w063112.w977788 I₀)
      (show Loc fun o => (w791235 p n (w651553 o + (v : ZMod (p ^ n)) * w479881 o) (Z o).1, w479881 o, (Z o).2.1, (Z o).2.2) from
        v724198.w863886 w072795.1 w943045.1 fun t e' => (w791235 p n t.1.1.1 t.1.2.1, e'.2, t.1.2.2.1, t.1.2.2.2))
      (Function.invFunOn φ w161820) φ Finset.univ Finset.univ
      (fun _ => Finset.mem_univ _) (fun _ => Finset.mem_univ _) hτ'
      (key _ ?_) (key _ ?_) (w463900 _ (by rw [Finset.card_univ])) (w463900 _ (by rw [Finset.card_univ]; exact hc))
    · intro o hA hB hG w713276
      apply w713276
      have hx := w675132 o hA hB
      show _ = Function.invFunOn φ w161820
        (w791235 p n (w651553 o + (v : ZMod (p ^ n)) * w479881 o) (Z o).1, w479881 o, (Z o).2.1, (Z o).2.2)
      rw [hx]
      exact (hφ.leftInvOn_invFunOn hG).symm
    · intro o hA hB hG w713276
      exact w713276 (w675132 o hA hB)

end w883580.Field.v690086.v893965
