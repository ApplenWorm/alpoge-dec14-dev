module
public import P.M93186
import P.M67877

@[expose] public section
noncomputable section
namespace w357961.w560388
open w080701
variable {p n : ℕ} [Fact p.Prime] {σ : Type} [Fintype σ] [DecidableEq σ] {E : σ × Bool → w131897 → ZMod (p ^ n)}

theorem w095198 {τ : Type} [Fintype τ] [DecidableEq τ] {E : τ → w131897 → ZMod (p ^ n)}
    (hE : w369767 fun ω α => E α ω) {k : τ → ℕ} (hk : ∀ α, k α ≤ n) : w369767 fun ω α => v040221 p (k α) (E α ω) := by
  let c := fun α => ZMod.castHom (pow_dvd_pow p (hk α)) (ZMod (p ^ k α))
  have := hE.comp (w904530
    (AddMonoidHom.pi fun α => (c α).toAddMonoidHom.comp (Pi.evalAddMonoidHom (fun _ : τ => ZMod (p ^ n)) α))
    (Function.Surjective.piMap fun α => ZMod.castHom_surjective (pow_dvd_pow p (hk α))))
  simp only [w659106 (hk _)]
  exact this

theorem w817473 (hE : w369767 fun ω α => E α ω) (β : σ) (y : ZMod (p ^ n)) :
    w369767 fun ω (_ : Unit) => (E (β, false) + y • E (β, true)) ω := by
  let ev := fun α => Pi.evalAddMonoidHom (fun _ : σ × Bool => ZMod (p ^ n)) α
  refine hE.comp (w904530 (AddMonoidHom.pi fun _ : Unit => ev (β, false) + y • ev (β, true)) fun c => ?_)
  exact ⟨Pi.single (β, false) (c ()), funext fun _ => by simp [ev]⟩

theorem w816477 (hE : w369767 fun ω α => E α ω) (β : σ) : w369767 fun ω (_ : Unit) => E (β, true) ω :=
  hE.comp (w904530 (AddMonoidHom.pi fun _ : Unit => Pi.evalAddMonoidHom (fun _ => ZMod (p ^ n)) (β, true))
    fun c => ⟨fun _ => c (), rfl⟩)

theorem w731748 {j : σ → ℕ} (hj : ∀ β, j β < n) (hE : w369767 fun ω α => E α ω) :
    ∃ (ι : σ → ℕ ↪ ℕ) (g : w328301), (∀ β β' l l', ι β l = ι β' l' → β = β') ∧
      ∀ β b, w205776 g (v724479 (p ^ (j β + 1)) (ι β (Bool.toNat b))) = v040221 p (j β + 1) ∘ E (β, b) := by
  let c : σ ↪ ℕ := (Fintype.equivFin σ).toEmbedding.trans Fin.valEmbedding
  let ι : σ → ℕ ↪ ℕ := fun β => ⟨Nat.pair (c β), fun _ _ e => (Nat.pair_eq_pair.1 e).2⟩
  have sep : ∀ β β' l l', ι β l = ι β' l' → β = β' := fun _ _ _ _ e => c.injective (Nat.pair_eq_pair.1 e).1
  let idx : σ × Bool ↪ ℕ := ⟨fun α => ι α.1 α.2.toNat, fun α α' e => by
    obtain ⟨e₁, e₂⟩ := Nat.pair_eq_pair.1 e
    exact Prod.ext (c.injective e₁) (by revert e₂; cases α.2 <;> cases α'.2 <;> simp)⟩
  have names := w075803.w150153.w822444 (fun α : σ × Bool => p ^ (j α.1 + 1))
    (fun _ => Nat.one_lt_pow (Nat.succ_ne_zero _) (Fact.out : p.Prime).one_lt) idx
  have w572015 := w095198 hE (k := fun α => j α.1 + 1) fun α => hj α.1
  obtain ⟨g, hg⟩ := conj' names.1 w572015.1 (w063112.w664926 names w572015)
  exact ⟨ι, g, sep, fun β b => funext fun ω => congrFun (congrFun hg ω) (β, b)⟩

omit [Fact p.Prime] in
theorem w689074 {ι ι' : ℕ ↪ ℕ} (h : ∀ l l', ι l ≠ ι' l') (q q' d d' : ℕ) :
    Disjoint (w490805 q ι d) (w490805 q' ι' d') := by
  refine Finset.disjoint_left.2 fun x hx hx' => ?_
  obtain ⟨l, -, rfl⟩ := Finset.mem_image.1 hx
  obtain ⟨l', -, e⟩ := Finset.mem_image.1 hx'
  exact h l l' (congrArg Prod.snd e).symm

variable {m : ℕ}
theorem w616397 {a : w617383 p m} {l : ℕ} (h : a l = 1) : w820074 a := by
  refine w201716.2 fun e => (w791363 (a l)).1 (h ▸ isUnit_one) ?_
  exact DFunLike.congr_fun e l

theorem w070819 (y : ZMod (p ^ (m + 1))) : w820074 (v663444 0 + y • v663444 1 : w617383 p m) :=
  w616397 (l := 0) (by simp)
theorem w470982 : w820074 (v663444 1 : w617383 p m) := w616397 (l := 1) (by simp)

end w357961.w560388
