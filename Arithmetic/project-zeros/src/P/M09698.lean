module

public import P.M68843
public import P.M26956
public import P.M52190

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.Filter

open w883580 w357961 w357961.w080701 w903466 w920300.w047857

structure w579524 (c : ℕ) (sc : w816080) (g : w566519) : Prop where
  w654594 : w111917 c sc g
  w641148 : (g.β * sc.T) ^ c ≤ sc.G
  w659948 : sc.G ^ c ≤ sc.ω.Λ
  w350050 : w648824.w841544 sc

def w141851 {κ m : ℕ} (E : Finset (Fin κ → Fin (m + 1) → ℤ)) : Finset (w536022 κ m → ℤ) :=
  E.map (Equiv.curry (Fin κ) (Fin (m + 1)) ℤ).symm.toEmbedding

abbrev w231710 {κ m : ℕ} (Q : Fin (m + 1) → ℕ) : Type := ∀ α : w536022 κ m, ZMod (Q α.2)

def w518834 {m : ℕ} (K : ℝ) (Q : Fin (m + 1) → ℕ) : Prop :=
  ∀ i : Fin (m + 1), ∑ l ∈ Finset.univ.filter (fun l : Fin (m + 1) => i < l),
    ((l : ℕ).choose i : ℝ) * 3 ^ ((l : ℕ) - i) * Q l * K ≤ Q i

def v516095 {κ m : ℕ} {Q : Fin (m + 1) → ℕ} (a : ℤ) (B : w231710 (κ := κ) Q) : w231710 (κ := κ) Q := fun α =>
  B α + (((∑ l ∈ Finset.univ.filter (fun l : Fin (m + 1) => α.2 < l),
    ((l : ℕ).choose α.2 : ℤ) * a ^ ((l : ℕ) - α.2) * ((B (α.1, l)).val : ℤ)) : ℤ) : ZMod (Q α.2))

theorem w958524 {κ m : ℕ} {Q : Fin (m + 1) → ℕ} (a : ℤ) :
    Function.Bijective (v516095 (κ := κ) (Q := Q) a) := by
  have hS : ∀ (B B' : w231710 (κ := κ) Q) (α : w536022 κ m), (∀ β : w536022 κ m, α.2 < β.2 → B β = B' β) →
      v516095 a B α - B α = v516095 a B' α - B' α := by
    intro B B' α h
    simp only [v516095, add_sub_cancel_left]
    refine congrArg (fun z : ℤ => (z : ZMod (Q α.2))) (Finset.sum_congr rfl fun l hl => ?_)
    rw [h (α.1, l) (Finset.mem_filter.mp hl).2]
  have inj : Function.Injective (v516095 (κ := κ) (Q := Q) a) := by
    intro B B' h
    have key : ∀ k : ℕ, ∀ α : w536022 κ m, m + 1 ≤ (α.2 : ℕ) + k → B α = B' α := by
      intro k
      induction k with
      | zero => intro α hα; have := α.2.isLt; omega
      | succ k ih =>
        intro α hα
        have e := hS B B' α fun β hβ => ih β (by have : (α.2 : ℕ) < β.2 := hβ; omega)
        rw [h] at e
        exact sub_right_injective e
    funext α
    exact key (m + 1) α (by omega)
  have surj : Function.Surjective (v516095 (κ := κ) (Q := Q) a) := by
    intro C
    let T : w231710 (κ := κ) Q → w231710 (κ := κ) Q := fun B α => C α - (v516095 a B α - B α)
    have hT : ∀ k : ℕ, ∀ α : w536022 κ m, m + 1 ≤ (α.2 : ℕ) + k →
        T^[k] (T 0) α = T^[k] (0 : w231710 (κ := κ) Q) α := by
      intro k
      induction k with
      | zero => intro α hα; have := α.2.isLt; omega
      | succ k ih =>
        intro α hα
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
        exact congrArg (C α - ·) (hS (T^[k] (T 0)) (T^[k] 0) α fun β hβ =>
          ih β (by have : (α.2 : ℕ) < β.2 := hβ; omega))
    have hfix : T (T^[m + 1] 0) = T^[m + 1] 0 := by
      rw [(Function.iterate_succ_apply' T (m + 1) 0).symm.trans (Function.iterate_succ_apply T (m + 1) 0)]
      funext α
      exact hT (m + 1) α (by omega)
    obtain ⟨X, hX⟩ : ∃ X, T X = X := ⟨_, hfix⟩
    refine ⟨X, funext fun α => ?_⟩
    have h1 : C α - (v516095 a X α - X α) = X α := congrFun hX α
    linear_combination -h1
  exact ⟨inj, surj⟩

def w907778 {κ m : ℕ} {Q : Fin (m + 1) → ℕ} (B : w231710 (κ := κ) Q) : ∀ α : w536022 κ m, ZMod (Q (Fin.rev α.2)) :=
  fun α => B (α.1, Fin.rev α.2)

theorem w565681 {κ m : ℕ} {Q : Fin (m + 1) → ℕ} : Function.Bijective (w907778 (κ := κ) (Q := Q)) := by
  exact (Equiv.piCongrLeft' (fun α : w536022 κ m => ZMod (Q α.2))
    ((Equiv.refl (Fin κ)).prodCongr Fin.revPerm)).bijective

theorem w322240 {Γ Γ' : Type} [Fintype Γ] [Fintype Γ'] {f : Γ' → Γ} (hf : Function.Bijective f) :
    v527728 f := by
  intro c
  have h1 : Nat.card {a // f a = c} = 1 :=
    Nat.card_eq_one_iff_unique.mpr ⟨⟨fun x y => Subtype.ext (hf.1 (x.2.trans y.2.symm))⟩,
      ⟨⟨_, (hf.2 c).choose_spec⟩⟩⟩
  rw [h1, one_mul]
  exact (Fintype.card_of_bijective hf).symm

variable {w : w883580.w178017}

def w117314 {sc : w816080} {κ m : ℕ} {Q : Fin (m + 1) → ℕ} [∀ i, NeZero (Q i)] {a : ℕ → ℝ → ℝ≥0}
    (J : ∀ i, w.w514595 sc (Q i) a) : v617641 → w889322 w (w231710 (κ := κ) Q)
  | some b => v477383.v663963 (v516095 b) (w322240 (w958524 b))
      (w889322.v361912 fun α : w536022 κ m => w889322.smul ((m : ℝ≥0) - (α.2 : ℕ)) (J α.2).tow223076.tow889322)
  | none => v477383.v663963 w907778 (w322240 w565681)
      (w889322.v361912 fun α : w536022 κ m => w889322.smul ((m : ℝ≥0) - (α.2 : ℕ)) (J (Fin.rev α.2)).tow223076.tow889322)

def w345773 {κ m N : ℕ} {𝓔 : Finset (w536022 κ m → ℤ)} {Q : Fin (m + 1) → ℕ} (c : ℤ) (B : w231710 (κ := κ) Q)
    (x : w799124 𝓔 N) : w231710 (κ := κ) Q :=
  fun α => B α + ((c * w877402 𝓔 N x α : ℤ) : ZMod (Q α.2))

theorem w889345 {κ m N : ℕ} [NeZero N] {𝓔 : Finset (w536022 κ m → ℤ)} {Q : Fin (m + 1) → ℕ}
    [∀ i, NeZero (Q i)] :
    v527728 fun p : w231710 (κ := κ) Q × w799124 𝓔 N => w345773 1 p.1 p.2 := by
  intro c
  have e : {p : w231710 (κ := κ) Q × w799124 𝓔 N // w345773 1 p.1 p.2 = c} ≃ w799124 𝓔 N :=
    { toFun := fun p => p.1.2
      invFun := fun x => ⟨(fun α => c α - ((1 * w877402 𝓔 N x α : ℤ) : ZMod (Q α.2)), x), by
        funext α
        exact sub_add_cancel (c α) _⟩
      left_inv := fun p => by
        obtain ⟨⟨B, x⟩, hp⟩ := p
        subst hp
        apply Subtype.ext
        refine Prod.ext ?_ rfl
        funext α
        exact add_sub_cancel_right (B α) _
      right_inv := fun x => rfl }
  have h1 : Nat.card {p : w231710 (κ := κ) Q × w799124 𝓔 N // w345773 1 p.1 p.2 = c} = Fintype.card (w799124 𝓔 N) :=
    (Nat.card_congr e).trans Nat.card_eq_fintype_card
  exact (congrArg (· * Fintype.card (w231710 (κ := κ) Q)) h1).trans
    ((mul_comm _ _).trans (Fintype.card_prod (w231710 (κ := κ) Q) (w799124 𝓔 N)).symm)

def w518276 {κ m N : ℕ} [NeZero N] (𝓔 : Finset (w536022 κ m → ℤ)) {Q : Fin (m + 1) → ℕ} [∀ i, NeZero (Q i)]
    (J : ∀ α : w536022 κ m, w889322 w (ZMod (Q α.2))) : w889322 w (w799124 𝓔 N) :=
  w889322.proj (v477383.w062687 1 Prod.fst
    (v477383.v663963 (fun p : w231710 (κ := κ) Q × w799124 𝓔 N => w345773 1 p.1 p.2) w889345 (w889322.v361912 J)))

structure w991617 (C c : ℕ) (sc : w816080) (g : w566519) (ε Θ : ℝ) (r κ m N : ℕ) (ϖ : ℝ≥0) (i₀ kl w202795 : ℕ) :
    Prop where
  ε_pos : 0 < ε
  w421817 : ε ≤ 1 / 10
  w551512 : g.η ≤ 1 / 10
  w219194 : κ = ⌈ε⁻¹ ^ 2⌉₊
  r_le_n : r ≤ sc.n
  w562341 : 1 ≤ m
  w340158 : m ≤ r
  r_le : (r : ℝ) ≤ Θ
  w823281 : (κ : ℝ) ≤ Θ
  w649033 : ε⁻¹ ≤ Θ
  w767261 : Real.log sc.Y ≤ Θ
  w076532 : 100 ≤ Θ
  w655083 : (C : ℝ) ≤ Θ
  w241964 : Θ ^ c ≤ sc.T
  w585913 : kl ≤ i₀
  w242219 : i₀ + w202795 ≤ g.K
  w631386 : (ϖ : ℝ) = 2 / 5 * (g.β * Real.exp (i₀ * g.η))
  w510850 : w202795 = ⌈Real.log 2 / g.η⌉₊
  w875444 : kl = ⌈Real.log ε⁻¹ / g.η⌉₊
  w265841 : ((C : ℝ) / ε) ^ r * sc.T ^ c ≤ N
  w701021 : Real.log N ≤ Θ

end w920300.Filter
