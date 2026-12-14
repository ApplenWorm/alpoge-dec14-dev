module
public import P.M71284
public import P.M84506
public import P.M75442

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace w883580
open w357961 w357961.w080701

def w932078 (H N' : ℕ) (v : ℤ) : w131897 → ℤ := fun o => w258373 H N' o + v * w752671 N' o

def w000129 (H N' : ℕ) : Finset v642603 := {v558972 H 0, v558972 N' 1, v558972 N' 2}

def w910283 (p n H N' : ℕ) : ℕ := H * N' / p ^ (n + 1)

structure w775264 (p n H N' : ℕ) [NeZero p] (v : ℤ) (w651553 w479881 : w131897 → ZMod (p ^ n)) (τ : ℝ) where
  E₁ : w131897 → ZMod (p ^ (n + 1))
  E₂ : w131897 → ZMod (p ^ (n + 1))
  R : w131897 → Fin (w910283 p n H N')
  R' : w131897 → Fin (w910283 p n H N')
  w405995 : w369767 fun o => (E₁ o, E₂ o, R o, R' o)
  w267359 : ∀ o, (((E₁ o).val : ℕ) : ZMod (p ^ n)) = w651553 o + (v : ZMod (p ^ n)) * w479881 o
  w106113 : ∀ o, (((E₂ o).val : ℕ) : ZMod (p ^ n)) = w479881 o
  dec : v780494 (fun o => w932078 H N' v o ≠ ((E₁ o).val : ℤ) + (p : ℤ) ^ (n + 1) * ((R o : ℕ) : ℤ)) ≤ τ
  w952105 : v780494 (fun o => w932078 H N' (v + p) o ≠
    ((E₁ o + (p : ZMod (p ^ (n + 1))) * E₂ o).val : ℤ) + (p : ℤ) ^ (n + 1) * ((R' o : ℕ) : ℤ)) ≤ τ
  top : ∃ (f : ZMod (p ^ (n + 1)) × ZMod (p ^ n) × Fin (w910283 p n H N') × Fin (w910283 p n H N') →
      ((m : w000129 H N') → Fin (w855532.size (m : v642603))))
    (g : ((m : w000129 H N') → Fin (w855532.size (m : v642603))) →
      ZMod (p ^ (n + 1)) × ZMod (p ^ n) × Fin (w910283 p n H N') × Fin (w910283 p n H N')),
    v780494 (fun o => w886509 (w000129 H N') o ≠ f (E₁ o, w479881 o, R o, R' o)) ≤ τ ∧
      v780494 (fun o => (E₁ o, w479881 o, R o, R' o) ≠ g (w886509 (w000129 H N') o)) ≤ τ

theorem w677625 {p n H N' H' : ℕ} [Fact p.Prime] (hH : 2 ≤ H) (hN : 2 ≤ N') (hHp : H ≤ p) {v : ℤ}
    (w573381 : |v| ≤ H') (hv' : |v + p - H| ≤ 2 * H') (hQ : p ^ (n + 1) ≤ H * N') {w651553 w479881 : w131897 → ZMod (p ^ n)}
    {τ₀ : ℝ} (w943045 : w369767 (v908891 w651553 w479881)) (hi : Indep w479881 (v908891 (w258373 H N') w651553))
    (h₁ : v780494 (fun o => w651553 o ≠ w398963 (p ^ n) (w258373 H N') o) ≤ τ₀)
    (h₂ : v780494 (fun o => w479881 o ≠ w398963 (p ^ n) (w752671 N') o) ≤ τ₀) :
    Nonempty (w775264 p n H N' v w651553 w479881
      (4 * τ₀ + 4 * (p : ℝ) ^ (n + 1) / (H * N') + 16 * H' / H)) := by
  classical
  have hpp : p.Prime := Fact.out
  have : NeZero p := ⟨hpp.ne_zero⟩
  have hc : 0 < H * N' / p ^ (n + 1) := Nat.div_pos hQ (pow_pos hpp.pos _)
  have : NeZero (H * N' / p ^ (n + 1)) := ⟨hc.ne'⟩
  have hTU : w369767 (w886509 (w627510 H N')) := w824000 _
  have w451795 := w387578 hTU (w763532 p n H N' v) (w261832 hH) (w290772 hH hN hHp)
  have w455506 : Loc fun o => w763532 p n H N' v (w886509 (w627510 H N') o) :=
    (w063112.w977788 _).comp (w763532 p n H N' v)
  have w093352 : w369767 fun o => (w651553 o + (v : ZMod (p ^ n)) * w479881 o, w479881 o) :=
    w063112.w523873 w943045
      ⟨fun w085426 => (w085426.1 + (v : ZMod (p ^ n)) * w085426.2, w085426.2), fun w085426 => (w085426.1 - (v : ZMod (p ^ n)) * w085426.2, w085426.2),
        fun w085426 => by simp, fun w085426 => by simp⟩
  have h0 : v780494 (fun o => (w651553 o + (v : ZMod (p ^ n)) * w479881 o, w479881 o) ≠
      (w763532 p n H N' v (w886509 (w627510 H N') o)).1) ≤ τ₀ + τ₀ := by
    refine le_trans (v724198.w268309 ?_) (add_le_add h₁ h₂)
    intro o h1 h2 h3
    apply h3
    have hb1 := not_not.mp h1
    have hb2 := not_not.mp h2
    simp only [w398963] at hb1 hb2
    rw [w850013 hH hN] at hb1
    rw [w613399 (H := H) hN] at hb2
    refine Prod.ext ?_ hb2
    show w651553 o + (v : ZMod (p ^ n)) * w479881 o = ((w158220 v (w886509 (w627510 H N') o) : ℤ) : ZMod (p ^ n))
    rw [hb1, hb2]
    unfold w158220
    push_cast
    ring
  obtain ⟨Z, w512847, w259312⟩ := w681081 w455506 w451795 w093352 h0
  obtain ⟨e, he, w278394⟩ := w264918 (ZMod p) w512847.1
  have w072795 : w369767 (v908891 (v908891 (fun o => (w651553 o + (v : ZMod (p ^ n)) * w479881 o, w479881 o)) Z) e) :=
    w250976.2 ⟨w512847, he, w278394.symm⟩
  let F : ((ZMod (p ^ n) × ZMod (p ^ n)) × (ZMod p × Fin (H * N' / p ^ (n + 1)) ×
      Fin (H * N' / p ^ (n + 1)))) × ZMod p →
      ZMod (p ^ (n + 1)) × ZMod (p ^ (n + 1)) × Fin (H * N' / p ^ (n + 1)) × Fin (H * N' / p ^ (n + 1)) :=
    fun t => (w791235 p n t.1.1.1 t.1.2.1, w791235 p n t.1.1.2 t.2, t.1.2.2.1, t.1.2.2.2)
  have hF : Function.Bijective F := by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨?_, ?_⟩
    · rintro ⟨⟨⟨x, y⟩, d, R, R'⟩, d'⟩ ⟨⟨⟨x₂, y₂⟩, d₂, R₂, R₂'⟩, d₂'⟩ h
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
    · simp only [Fintype.card_prod, ZMod.card, Fintype.card_fin]
      ring
  have w531711 := w063112.w523873 w072795 (Equiv.ofBijective F hF)
  have hg := w592715 (n := n) hH hN w573381 hv'
  have w361710 : v780494 (fun o => Z o ≠ (w763532 p n H N' v (w886509 (w627510 H N') o)).2) ≤
      v780494 (fun o => ¬ w675726 p n H N' v (w886509 (w627510 H N') o)) + (τ₀ + τ₀) := w259312
  have key : ∀ A : w131897 → Prop, (∀ o, (w651553 o + (v : ZMod (p ^ n)) * w479881 o, w479881 o) =
      (w763532 p n H N' v (w886509 (w627510 H N') o)).1 → Z o = (w763532 p n H N' v (w886509 (w627510 H N') o)).2 →
      w675726 p n H N' v (w886509 (w627510 H N') o) → ¬ A o) →
      v780494 A ≤ 4 * τ₀ + 4 * (p : ℝ) ^ (n + 1) / (H * N') + 16 * H' / H := by
    intro A hA
    have s1 : v780494 A ≤ v780494 (fun o => (w651553 o + (v : ZMod (p ^ n)) * w479881 o, w479881 o) ≠
        (w763532 p n H N' v (w886509 (w627510 H N') o)).1) +
        v780494 (fun o => Z o ≠ (w763532 p n H N' v (w886509 (w627510 H N') o)).2 ∨
          ¬ w675726 p n H N' v (w886509 (w627510 H N') o)) := by
      refine v724198.w268309 ?_
      intro o h1 h2 w755786
      refine hA o (not_not.mp h1) ?_ ?_ w755786
      · by_contra h
        exact h2 (Or.inl h)
      · by_contra h
        exact h2 (Or.inr h)
    have s2 : v780494 (fun o => Z o ≠ (w763532 p n H N' v (w886509 (w627510 H N') o)).2 ∨
        ¬ w675726 p n H N' v (w886509 (w627510 H N') o)) ≤
        v780494 (fun o => Z o ≠ (w763532 p n H N' v (w886509 (w627510 H N') o)).2) +
        v780494 (fun o => ¬ w675726 p n H N' v (w886509 (w627510 H N') o)) := by
      refine v724198.w268309 ?_
      intro o h1 h2 h3
      exact h3.elim h1 h2
    have e1 : 6 * (H' : ℝ) / H = 6 * ((H' : ℝ) / H) := by ring
    have e2 : 16 * (H' : ℝ) / H = 16 * ((H' : ℝ) / H) := by ring
    have w694113 : 2 * (p : ℝ) ^ (n + 1) / (H * N') = 2 * ((p : ℝ) ^ (n + 1) / (H * N')) := by ring
    have w033666 : 4 * (p : ℝ) ^ (n + 1) / (H * N') = 4 * ((p : ℝ) ^ (n + 1) / (H * N')) := by ring
    have hnn : 0 ≤ (H' : ℝ) / H := by positivity
    rw [e1, w694113] at hg
    rw [e2, w033666]
    linarith
  have hL : ∀ o w, w932078 H N' w o = w158220 w (w886509 (w627510 H N') o) := by
    intro o w
    unfold w932078 w158220
    rw [w850013 hH hN, w613399 hN]
  have w675132 : ∀ o, (w651553 o + (v : ZMod (p ^ n)) * w479881 o, w479881 o) = (w763532 p n H N' v (w886509 (w627510 H N') o)).1 →
      Z o = (w763532 p n H N' v (w886509 (w627510 H N') o)).2 → w675726 p n H N' v (w886509 (w627510 H N') o) →
      (w791235 p n (w651553 o + (v : ZMod (p ^ n)) * w479881 o) (Z o).1, w479881 o, (Z o).2.1, (Z o).2.2) =
        w851014 p n H N' v (w886509 (w627510 H N') o) := by
    intro o hA hB hG
    have hA1 : w651553 o + (v : ZMod (p ^ n)) * w479881 o = (w763532 p n H N' v (w886509 (w627510 H N') o)).1.1 :=
      congrArg Prod.fst hA
    have hA2 : w479881 o = (w763532 p n H N' v (w886509 (w627510 H N') o)).1.2 := congrArg Prod.snd hA
    rw [hA1, hB, w606857 hG.1, hA2]
    rfl
  refine ⟨{
    E₁ := fun o => w791235 p n (w651553 o + (v : ZMod (p ^ n)) * w479881 o) (Z o).1
    E₂ := fun o => w791235 p n (w479881 o) (e o)
    R := fun o => (Z o).2.1
    R' := fun o => (Z o).2.2
    w405995 := w531711
    w267359 := fun o => w720569 _ _
    w106113 := fun o => w720569 _ _
    dec := ?_
    w952105 := ?_
    top := ?_ }⟩
  · refine key _ ?_
    intro o hA hB hG w713276
    apply w713276
    have h := congrArg (fun t => t.1) (w675132 o hA hB hG)
    have h' := congrArg (fun t => t.2.2.1) (w675132 o hA hB hG)
    simp only at h h'
    rw [h, h', hL o v]
    have := w892430 (c := H * N' / p ^ (n + 1)) (Q := p ^ (n + 1)) hG.1 hG.2.1
    push_cast at this
    exact this.symm
  · refine key _ ?_
    intro o hA hB hG w713276
    apply w713276
    have h := congrArg (fun t => t.1) (w675132 o hA hB hG)
    have h' := congrArg (fun t => t.2.2.2) (w675132 o hA hB hG)
    have hY : w479881 o = (w430884 (w886509 (w627510 H N') o) : ZMod (p ^ n)) := congrArg Prod.snd hA
    simp only at h h'
    have hsum : w791235 p n (w651553 o + (v : ZMod (p ^ n)) * w479881 o) (Z o).1 +
        (p : ZMod (p ^ (n + 1))) * w791235 p n (w479881 o) (e o) =
        (w158220 (v + p) (w886509 (w627510 H N') o) : ZMod (p ^ (n + 1))) := by
      rw [h, w599364 hY, w328582]
      unfold w851014
      push_cast
      ring
    rw [hsum, h', hL o (v + p)]
    have := w892430 (c := H * N' / p ^ (n + 1)) (Q := p ^ (n + 1)) hG.2.2.1 hG.2.2.2
    push_cast at this
    exact this.symm
  · refine ⟨w980063 p n H N' v, w851014 p n H N' v, key _ ?_, key _ ?_⟩
    · intro o hA hB hG w713276
      apply w713276
      exact ((congrArg (w980063 p n H N' v) (w675132 o hA hB hG)).trans (w242415 hH hG)).symm
    · intro o hA hB hG w713276
      exact w713276 (w675132 o hA hB hG)

end w883580
