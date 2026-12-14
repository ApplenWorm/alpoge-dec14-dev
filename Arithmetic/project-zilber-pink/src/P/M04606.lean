module

public import P.M69870
public import P.M88880
public import P.M22129
public import P.M70893
public import P.M74183

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

noncomputable section
namespace w883580
open w357961 w357961.w080701 w357961.w080701.w063112

variable {p : ℕ} [Fact p.Prime] {n : ℕ} {σ₀ σ₁ : Type} [Fintype σ₀] [DecidableEq σ₀] [Fintype σ₁]
  [DecidableEq σ₁] (j : σ₁)

theorem w293930 {τ : ℝ} {M : ℕ} [NeZero M] {w743383 w700772 : Type} [Fintype w743383] [Fintype w700772] (X : w131897 → ZMod M)
    (T₀ : w131897 → w743383) (T₁ : w131897 → w700772) (w029736 : w369767 fun ω => (X ω, T₀ ω, T₁ ω))
    (V : Option (σ₀ ⊕ σ₁) → w131897 → ℤ) (hV : V none = w136914 X)
    (w846249 : ∀ a, Loc (V (some (.inl a))) ∧ w704569 (V (some (.inl a))) T₀)
    (hV₁ : ∀ b', Loc (V (some (.inr b'))) ∧ w704569 (V (some (.inr b'))) T₁)
    (E : Option (σ₀ ⊕ σ₁) → w131897 → ZMod (p ^ n)) (hE : w098394 τ E V) (v' : ℤ)
    (w069565 : v780494 (fun ω => w136914 (v156606 X (fun ω => v' * V (some (.inr j)) ω)) ω ≠
      w136914 X ω + v' * V (some (.inr j)) ω) ≤ τ) :
    ∃ (R₀ : w131897 → σ₀ → ZMod (p ^ n)) (R₁ : w131897 → σ₁ → ZMod (p ^ n)) (R₂ : w131897 → ZMod (p ^ n))
      (E'' : Option (σ₀ ⊕ σ₁) → w131897 → ZMod (p ^ n)) (Z₀ : w131897 → w743383) (Z₁ : w131897 → w700772) (Z₂ : w131897 → ZMod M),
      w369767 (fun ω => (R₂ ω, R₀ ω, R₁ ω)) ∧
      Indep (fun ω => ((fun α => E α ω), X ω, T₀ ω, T₁ ω)) (fun ω => (R₂ ω, R₀ ω, R₁ ω)) ∧
      w369767 (fun ω α => E'' α ω) ∧
      w369767 (fun ω => ((E'' none ω + (v' : ZMod (p ^ n)) * E'' (some (.inr j)) ω, Z₂ ω),
        ((fun a => E'' (some (.inl a)) ω), Z₀ ω), ((fun b' => E'' (some (.inr b')) ω), Z₁ ω))) ∧
      (∀ (s : ZMod (p ^ n)) α, v780494 (fun ω => w026286 E none (some (.inr j)) s α ω ≠
        w026286 E'' none (some (.inr j)) s α ω) ≤ 8 * Fintype.card (Option (σ₀ ⊕ σ₁)) * τ) ∧
      w704569 (fun ω => ((fun b' => E'' (some (.inr b')) ω), Z₁ ω)) (v908891 T₁ R₁) ∧
      w704569 (v908891 T₁ R₁) (fun ω => ((fun b' => E'' (some (.inr b')) ω), Z₁ ω)) ∧
      w704569 (fun ω => (E'' none ω + (v' : ZMod (p ^ n)) * E'' (some (.inr j)) ω, Z₂ ω,
          (fun a => E'' (some (.inl a)) ω), Z₀ ω))
        (fun ω => (v156606 X (fun ω => v' * V (some (.inr j)) ω) ω, R₂ ω, T₀ ω, R₀ ω)) ∧
      w704569 (fun ω => (v156606 X (fun ω => v' * V (some (.inr j)) ω) ω, R₂ ω, T₀ ω, R₀ ω))
        (fun ω => (E'' none ω + (v' : ZMod (p ^ n)) * E'' (some (.inr j)) ω, Z₂ ω,
          (fun a => E'' (some (.inl a)) ω), Z₀ ω)) := by
  classical
  have w990265 : ∀ {Γ : Type} {Z : w131897 → Γ} {V' : w131897 → ℤ}, w704569 V' Z → ∃ g : Γ → ℤ, ∀ ω, V' ω = g (Z ω) := by
    intro Γ Z V' h
    refine ⟨fun c => if hc : ∃ ω, Z ω = c then V' hc.choose else 0, fun ω => ?_⟩
    have hc : ∃ ω', Z ω' = Z ω := ⟨ω, rfl⟩
    dsimp only
    rw [dite_cond_eq_true (eq_true hc)]
    exact h _ _ hc.choose_spec.symm
  choose g₀ hg₀ using fun a => w990265 (w846249 a).2
  choose g₁ hg₁ using fun b' => w990265 (hV₁ b').2
  have w551961 : 0 ≤ τ := le_trans (w357961.w080701.v724198.w814336 _) (hE.2 none)
  have w574403 : ∀ B C : w131897 → Prop, v780494 (fun ω => B ω ∨ C ω) ≤ v780494 B + v780494 C :=
    fun B C => w357961.w080701.v724198.w268309 fun ω hB hC h => h.elim hB hC
  have w326415 : ∀ {A B C D : Type} {Z₁ : w131897 → A} {Z₂ : w131897 → B} {Y₁ : w131897 → C} {Y₂ : w131897 → D},
      w704569 Z₁ Y₁ → w704569 Z₂ Y₂ → w704569 (v908891 Z₁ Z₂) (v908891 Y₁ Y₂) :=
    fun h₁ h₂ ω ω' h => Prod.ext (h₁ ω ω' (congrArg Prod.fst h)) (h₂ ω ω' (congrArg Prod.snd h))
  have w006933 : ∀ {A B C : Type} {Z₁ : w131897 → A} {Z₂ : w131897 → B} {Z₃ : w131897 → C},
      w704569 Z₁ Z₂ → w704569 Z₂ Z₃ → w704569 Z₁ Z₃ := fun h h' ω ω' e => h ω ω' (h' ω ω' e)
  set w220291 := v156606 X (fun ω => v' * V (some (.inr j)) ω) with hXs
  have w984083 : ∀ ω, w220291 ω = X ω + ((v' * g₁ j (T₁ ω) : ℤ) : ZMod M) := by
    intro ω
    simp only [hXs, v156606, hg₁ j ω]
  have w388665 : w369767 fun ω => (w220291 ω, T₀ ω, T₁ ω) := by
    let w679729 : ZMod M × w743383 × w700772 ≃ ZMod M × w743383 × w700772 :=
      { toFun := fun y => (y.1 + ((v' * g₁ j y.2.2 : ℤ) : ZMod M), y.2.1, y.2.2)
        invFun := fun y => (y.1 - ((v' * g₁ j y.2.2 : ℤ) : ZMod M), y.2.1, y.2.2)
        left_inv := fun y => by simp
        right_inv := fun y => by simp }
    have e : (fun ω => (w220291 ω, T₀ ω, T₁ ω)) = fun ω => w679729 (X ω, T₀ ω, T₁ ω) :=
      funext fun ω => by simp [w679729, w984083 ω]
    rw [e]
    exact w523873 w029736 w679729
  have w820612 : Loc (fun ω => ((fun α => E α ω), X ω, T₀ ω, T₁ ω)) := Loc.v908891 hE.1.1 w029736.1
  obtain ⟨R, w286941, w384496⟩ :=
    w357961.w080701.w264918 (ZMod (p ^ n) × (σ₀ → ZMod (p ^ n)) × (σ₁ → ZMod (p ^ n))) w820612
  have w079372 : w704569 (fun ω => (w220291 ω, T₀ ω, T₁ ω)) (fun ω => ((fun α => E α ω), X ω, T₀ ω, T₁ ω)) := by
    intro ω ω' h
    simp only [Prod.mk.injEq] at h
    obtain ⟨-, hX, h0, h1⟩ := h
    simp only [w984083, hX, h0, h1]
  have w297935 : Indep (fun ω => (w220291 ω, T₀ ω, T₁ ω)) R := Indep.mono w384496.symm w079372 (w656511 R)
  have hU : w369767 (v908891 (fun ω => (w220291 ω, T₀ ω, T₁ ω)) R) := w250976.2 ⟨w388665, w286941, w297935⟩
  obtain ⟨R₂, hR₂⟩ : ∃ R₂ : w131897 → ZMod (p ^ n), R₂ = fun ω => (R ω).1 := ⟨_, rfl⟩
  obtain ⟨R₀, hR₀⟩ : ∃ R₀ : w131897 → σ₀ → ZMod (p ^ n), R₀ = fun ω => (R ω).2.1 := ⟨_, rfl⟩
  obtain ⟨R₁, hR₁⟩ : ∃ R₁ : w131897 → σ₁ → ZMod (p ^ n), R₁ = fun ω => (R ω).2.2 := ⟨_, rfl⟩
  have hP : w369767 (v908891 (v908891 w220291 R₂) (v908891 (v908891 T₀ R₀) (v908891 T₁ R₁))) := by
    let w188036 : (ZMod M × w743383 × w700772) × (ZMod (p ^ n) × (σ₀ → ZMod (p ^ n)) × (σ₁ → ZMod (p ^ n))) ≃
        (ZMod M × ZMod (p ^ n)) × (w743383 × (σ₀ → ZMod (p ^ n))) × (w700772 × (σ₁ → ZMod (p ^ n))) :=
      { toFun := fun u => ((u.1.1, u.2.1), (u.1.2.1, u.2.2.1), (u.1.2.2, u.2.2.2))
        invFun := fun w => ((w.1.1, w.2.1.1, w.2.2.1), (w.1.2, w.2.1.2, w.2.2.2))
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    rw [hR₂, hR₀, hR₁]
    exact w523873 hU w188036
  obtain ⟨hP₂, w839082, hi₂⟩ := w250976.1 hP
  obtain ⟨hP₀, hP₁, hi₀₁⟩ := w250976.1 w839082
  obtain ⟨w173041, w083101, w398306⟩ := w250976.1 hP₂
  obtain ⟨w895932, w915874, hi₀'⟩ := w250976.1 hP₀
  obtain ⟨w292444, w147243, w243821⟩ := w250976.1 hP₁
  obtain ⟨E₀, w636585⟩ : ∃ E₀ : w131897 → σ₀ → ZMod (p ^ n), E₀ = fun ω a => E (some (.inl a)) ω := ⟨_, rfl⟩
  obtain ⟨E₁, w371426⟩ : ∃ E₁ : w131897 → σ₁ → ZMod (p ^ n), E₁ = fun ω b => E (some (.inr b)) ω := ⟨_, rfl⟩
  obtain ⟨w760503, w974015⟩ : ∃ w760503 : w131897 → ZMod (p ^ n),
      w760503 = fun ω => E none ω + (v' : ZMod (p ^ n)) * E (some (.inr j)) ω := ⟨_, rfl⟩
  obtain ⟨w568087, w546330⟩ : ∃ w568087 : w743383 → σ₀ → ZMod (p ^ n), w568087 = fun t a => ((g₀ a t : ℤ) : ZMod (p ^ n)) :=
    ⟨_, rfl⟩
  obtain ⟨κ₁, hκ₁⟩ : ∃ κ₁ : w700772 → σ₁ → ZMod (p ^ n), κ₁ = fun t b => ((g₁ b t : ℤ) : ZMod (p ^ n)) :=
    ⟨_, rfl⟩
  obtain ⟨w731282, w709706⟩ : ∃ w731282 : ZMod M → ZMod (p ^ n), w731282 = fun x => (((x.val : ℕ) : ℤ) : ZMod (p ^ n)) :=
    ⟨_, rfl⟩
  have w102753 : w369767 E₀ := by
    let f : (Option (σ₀ ⊕ σ₁) → ZMod (p ^ n)) →+ (σ₀ → ZMod (p ^ n)) :=
      { toFun := fun e a => e (some (.inl a)), map_zero' := rfl, map_add' := fun _ _ => rfl }
    rw [w636585]
    exact hE.1.comp (w904530 f fun c => ⟨fun α => Option.elim α 0 (Sum.elim c 0), rfl⟩)
  have w493624 : w369767 E₁ := by
    let f : (Option (σ₀ ⊕ σ₁) → ZMod (p ^ n)) →+ (σ₁ → ZMod (p ^ n)) :=
      { toFun := fun e b => e (some (.inr b)), map_zero' := rfl, map_add' := fun _ _ => rfl }
    rw [w371426]
    exact hE.1.comp (w904530 f fun c => ⟨fun α => Option.elim α 0 (Sum.elim 0 c), rfl⟩)
  have w515056 : w369767 w760503 := by
    let f : (Option (σ₀ ⊕ σ₁) → ZMod (p ^ n)) →+ ZMod (p ^ n) :=
      AddMonoidHom.mk' (fun e => e none + (v' : ZMod (p ^ n)) * e (some (.inr j)))
        (fun a b => by simp only [Pi.add_apply]; ring)
    rw [w974015]
    exact hE.1.comp (w904530 f fun c => ⟨fun α => Option.elim α c 0, by simp [f]⟩)

  have w242663 : v780494 (fun ω => E₀ ω ≠ w568087 (T₀ ω)) ≤ Fintype.card σ₀ * τ := by
    refine le_trans (w357961.w080701.v724198.w344807 fun ω h => ?_) (le_trans (w370327 Finset.univ
      (fun a ω => E (some (.inl a)) ω ≠ w398963 (p ^ n) (V (some (.inl a))) ω)) ?_)
    · by_contra hc
      push Not at hc
      exact h (funext fun a => by rw [w636585, w546330]; simp only [hc a (Finset.mem_univ a), w398963, hg₀ a ω])
    · calc ∑ a ∈ Finset.univ, v780494 (fun ω => E (some (.inl a)) ω ≠ w398963 (p ^ n) (V (some (.inl a))) ω)
          ≤ ∑ _a ∈ (Finset.univ : Finset σ₀), τ := Finset.sum_le_sum fun a _ => hE.2 _
        _ = Fintype.card σ₀ * τ := by simp [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hτ₁ : v780494 (fun ω => E₁ ω ≠ κ₁ (T₁ ω)) ≤ Fintype.card σ₁ * τ := by
    refine le_trans (w357961.w080701.v724198.w344807 fun ω h => ?_) (le_trans (w370327 Finset.univ
      (fun b ω => E (some (.inr b)) ω ≠ w398963 (p ^ n) (V (some (.inr b))) ω)) ?_)
    · by_contra hc
      push Not at hc
      exact h (funext fun b => by rw [w371426, hκ₁]; simp only [hc b (Finset.mem_univ b), w398963, hg₁ b ω])
    · calc ∑ b ∈ Finset.univ, v780494 (fun ω => E (some (.inr b)) ω ≠ w398963 (p ^ n) (V (some (.inr b))) ω)
          ≤ ∑ _b ∈ (Finset.univ : Finset σ₁), τ := Finset.sum_le_sum fun b _ => hE.2 _
        _ = Fintype.card σ₁ * τ := by simp [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have w781119 : v780494 (fun ω => w760503 ω ≠ w731282 (w220291 ω)) ≤ 3 * τ := by
    refine le_trans (w357961.w080701.v724198.w344807 (B := fun ω => E none ω ≠ w398963 (p ^ n) (V none) ω ∨
      (E (some (.inr j)) ω ≠ w398963 (p ^ n) (V (some (.inr j))) ω ∨
        w136914 w220291 ω ≠ w136914 X ω + v' * V (some (.inr j)) ω)) fun ω h => ?_) ?_
    · by_contra hc
      simp only [not_or, not_not] at hc
      obtain ⟨h1, h2, h3⟩ := hc
      apply h
      have w694113 : (((w220291 ω).val : ℤ) : ZMod (p ^ n)) =
          ((w136914 X ω + v' * V (some (.inr j)) ω : ℤ) : ZMod (p ^ n)) := by
        rw [← h3]; rfl
      rw [w974015, w709706]
      simp only
      rw [h1, h2, w694113, hV]
      simp only [w398963, w136914]
      push_cast
      ring
    · refine le_trans (w574403 _ _) (le_trans (add_le_add le_rfl (w574403 _ _)) ?_)
      have := hE.2 none
      have := hE.2 (some (.inr j))
      linarith
  obtain ⟨w678339, Z₁, hu₁, hf₁, hb₁, hp₁⟩ := w529257 w292444 w147243 w243821 κ₁ w493624 hτ₁
  obtain ⟨w196541, Z₀, w407711, hf₀, hb₀, hp₀⟩ := w529257 w895932 w915874 hi₀' w568087 w102753 w242663
  obtain ⟨w148449, Z₂, w625572, w524057, hbL, hpL⟩ := w529257 w173041 w083101 w398306 w731282 w515056 w781119
  obtain ⟨E'', w005286⟩ : ∃ E'' : Option (σ₀ ⊕ σ₁) → w131897 → ZMod (p ^ n), E'' = fun α => Option.elim α
      (fun ω => w148449 ω - (v' : ZMod (p ^ n)) * w678339 ω j)
      (Sum.elim (fun a ω => w196541 ω a) (fun b ω => w678339 ω b)) := ⟨_, rfl⟩
  have w052936 : ∀ ω, E'' none ω = w148449 ω - (v' : ZMod (p ^ n)) * w678339 ω j := fun ω => by rw [w005286]; rfl
  have w076856 : ∀ a ω, E'' (some (.inl a)) ω = w196541 ω a := fun a ω => by rw [w005286]; rfl
  have w400209 : ∀ b ω, E'' (some (.inr b)) ω = w678339 ω b := fun b ω => by rw [w005286]; rfl
  have w036682 : ∀ ω, E'' none ω + (v' : ZMod (p ^ n)) * E'' (some (.inr j)) ω = w148449 ω := fun ω => by
    rw [w052936, w400209]; ring
  have w492242 : Indep (v908891 w196541 Z₀) (v908891 w678339 Z₁) := Indep.mono hi₀₁ hf₀ hf₁
  have w824317 : Indep (v908891 w148449 Z₂) (v908891 (v908891 w196541 Z₀) (v908891 w678339 Z₁)) := Indep.mono hi₂ w524057 (w326415 hf₀ hf₁)
  refine ⟨R₀, R₁, R₂, E'', Z₀, Z₁, Z₂, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hR₂, hR₀, hR₁]; exact w286941
  · rw [hR₂, hR₀, hR₁]; exact w384496.symm
  · let g : ZMod (p ^ n) × (σ₀ → ZMod (p ^ n)) × (σ₁ → ZMod (p ^ n)) →+ (Option (σ₀ ⊕ σ₁) → ZMod (p ^ n)) :=
      AddMonoidHom.mk' (fun w α => Option.elim α (w.1 - (v' : ZMod (p ^ n)) * w.2.2 j) (Sum.elim w.2.1 w.2.2))
        (fun a b => by
          funext α
          rcases α with _ | s
          · simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, Option.elim]; ring
          · rcases s with a' | b' <;> rfl)
    have hg : Function.Surjective g := fun e => ⟨(e none + (v' : ZMod (p ^ n)) * e (some (.inr j)),
      fun a => e (some (.inl a)), fun b => e (some (.inr b))), by
        funext α
        rcases α with _ | s
        · simp [g]
        · rcases s with a' | b' <;> rfl⟩
    have hW : w369767 (v908891 w148449 (v908891 w196541 w678339)) :=
      w250976.2 ⟨w812984 w625572, w250976.2 ⟨w812984 w407711, w812984 hu₁,
        Indep.mono w492242 (w918754 w196541 Z₀) (w918754 w678339 Z₁)⟩,
        Indep.mono w824317 (w918754 w148449 Z₂) (w326415 (w918754 w196541 Z₀) (w918754 w678339 Z₁))⟩
    have e : (fun ω α => E'' α ω) = ⇑g ∘ v908891 w148449 (v908891 w196541 w678339) := by
      funext ω α
      rcases α with _ | s
      · simp [g, w052936]
      · rcases s with a' | b'
        · simp [g, w076856]
        · simp [g, w400209]
    rw [e]
    exact hW.comp (w904530 g hg)
  · simp only [w036682]
    simp only [w076856, w400209]
    exact w250976.2 ⟨w625572, w250976.2 ⟨w407711, hu₁, w492242⟩, w824317⟩

  · intro s α
    have w763468 : ∀ ω, w760503 ω = w731282 (w220291 ω) → w148449 ω = w731282 (w220291 ω) → E₀ ω = w568087 (T₀ ω) → w196541 ω = w568087 (T₀ ω) →
        E₁ ω = κ₁ (T₁ ω) → w678339 ω = κ₁ (T₁ ω) → ∀ β, E'' β ω = E β ω := by
      intro ω h1 h2 h3 h4 h5 w911673 β
      rcases β with _ | a | b
      · rw [w052936, h2, ← h1, w911673, ← h5, w974015, w371426]
        ring
      · rw [w076856, h4, ← h3, w636585]
      · rw [w400209, w911673, ← h5, w371426]
    have w800729 : ∀ ω, (∀ β, E'' β ω = E β ω) → w026286 E none (some (.inr j)) s α ω =
        w026286 E'' none (some (.inr j)) s α ω := by
      intro ω h
      simp only [w026286, Function.update_apply]
      split_ifs <;> simp only [h]
    calc v780494 (fun ω => w026286 E none (some (.inr j)) s α ω ≠ w026286 E'' none (some (.inr j)) s α ω)
        ≤ v780494 (fun ω => w760503 ω ≠ w731282 (w220291 ω) ∨ w148449 ω ≠ w731282 (w220291 ω) ∨ E₀ ω ≠ w568087 (T₀ ω) ∨
            w196541 ω ≠ w568087 (T₀ ω) ∨ E₁ ω ≠ κ₁ (T₁ ω) ∨ w678339 ω ≠ κ₁ (T₁ ω)) :=
          w357961.w080701.v724198.w344807 fun ω h => by
            by_contra hc
            simp only [not_or, not_not] at hc
            exact h (w800729 ω (w763468 ω hc.1 hc.2.1 hc.2.2.1 hc.2.2.2.1 hc.2.2.2.2.1 hc.2.2.2.2.2))
      _ ≤ 3 * τ + (3 * τ + (Fintype.card σ₀ * τ + (Fintype.card σ₀ * τ +
            (Fintype.card σ₁ * τ + Fintype.card σ₁ * τ)))) := by
          refine le_trans (w574403 _ _) (add_le_add w781119 (le_trans (w574403 _ _) (add_le_add hpL
            (le_trans (w574403 _ _) (add_le_add w242663 (le_trans (w574403 _ _) (add_le_add hp₀
              (le_trans (w574403 _ _) (add_le_add hτ₁ hp₁)))))))))
      _ ≤ 8 * Fintype.card (Option (σ₀ ⊕ σ₁)) * τ := by
          rw [Fintype.card_option, Fintype.card_sum]
          push_cast
          have h0 := mul_nonneg (Nat.cast_nonneg (α := ℝ) (Fintype.card σ₀)) w551961
          have h1 := mul_nonneg (Nat.cast_nonneg (α := ℝ) (Fintype.card σ₁)) w551961
          nlinarith
  · simp only [w400209]
    exact hf₁
  · simp only [w400209]
    exact hb₁
  · simp only [w036682, w076856]
    intro ω ω' h
    simp only [Prod.mk.injEq] at h
    obtain ⟨h1, h2, h3, h4⟩ := h
    have a := w524057 ω ω' (by simp only [v908891, h1, h2])
    have b := hf₀ ω ω' (by simp only [v908891, h3, h4])
    simp only [v908891, Prod.mk.injEq] at a b
    simp only [Prod.mk.injEq]
    exact ⟨a.1, a.2, b.1, b.2⟩
  · simp only [w036682, w076856]
    intro ω ω' h
    simp only [Prod.mk.injEq] at h
    obtain ⟨h1, h2, h3, h4⟩ := h
    have a := hbL ω ω' (by simp only [v908891, h1, h2])
    have b := hb₀ ω ω' (by simp only [v908891, h3, h4])
    simp only [v908891, Prod.mk.injEq] at a b
    simp only [Prod.mk.injEq]
    exact ⟨a.1, a.2, b.1, b.2⟩

end w883580
