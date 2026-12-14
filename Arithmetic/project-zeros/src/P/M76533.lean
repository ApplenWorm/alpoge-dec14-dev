module
public import P.M93186
import P.M67877

@[expose] public section
noncomputable section
namespace w357961.w560388
open w080701
variable {p n : ℕ} [Fact p.Prime] {σ : Type} [Fintype σ] [DecidableEq σ]
  {E : σ × Bool → w131897 → ZMod (p ^ n)}

theorem w095198 {τ : Type} [Fintype τ] [DecidableEq τ] {E : τ → w131897 → ZMod (p ^ n)}
    (hE : w369767 fun ω α => E α ω) {k : τ → ℕ} (hk : ∀ α, k α ≤ n) :
    w369767 fun ω α => v040221 p (k α) (E α ω) :=
  hE.comp <| w904530 (AddMonoidHom.mk' (fun (x : τ → ZMod (p ^ n)) α => v040221 p (k α) (x α))
    fun _ _ => funext fun α => w315292 (hk α) _ _) fun c => ⟨fun α => (c α).val, funext fun α => by
      simp [w659106 (hk α)]⟩

theorem w817473 (hE : w369767 fun ω α => E α ω) (β : σ) (y : ZMod (p ^ n)) :
    w369767 fun ω (_ : Unit) => (E (β, false) + y • E (β, true)) ω :=
  hE.comp <| w904530 (AddMonoidHom.mk'
    (fun (x : σ × Bool → ZMod (p ^ n)) (_ : Unit) => x (β, false) + y • x (β, true))
    fun _ _ => funext fun _ => by simp only [Pi.add_apply, smul_add]; abel)
    fun c => ⟨Pi.single (β, false) (c ()), funext fun _ => by simp⟩

theorem w816477 (hE : w369767 fun ω α => E α ω) (β : σ) : w369767 fun ω (_ : Unit) => E (β, true) ω :=
  ((w834876.1 hE).1 (β, true)).comp (w546029 (Equiv.funUnique Unit _).symm)

theorem w731748 {j : σ → ℕ} (hj : ∀ β, j β < n) (hE : w369767 fun ω α => E α ω) :
    ∃ (ι : σ → ℕ ↪ ℕ) (g : w328301), (∀ β β' l l', ι β l = ι β' l' → β = β') ∧
      ∀ β b, w205776 g (v724479 (p ^ (j β + 1)) (ι β (Bool.toNat b))) = v040221 p (j β + 1) ∘ E (β, b) := by
  let c := Fintype.equivFin σ
  have hc : ∀ {β β'}, (c β : ℕ) = c β' → β = β' := fun h => c.injective (Fin.ext h)
  let ι : σ → ℕ ↪ ℕ := fun β => ⟨Nat.pair (c β), fun _ _ h => (Nat.pair_eq_pair.1 h).2⟩
  let idx : σ × Bool ↪ ℕ := ⟨fun α => ι α.1 α.2.toNat, fun ⟨_, b⟩ ⟨_, b'⟩ h => by
    obtain ⟨h₁, h₂⟩ := Nat.pair_eq_pair.1 h; cases hc h₁; cases b <;> cases b' <;> simp_all⟩
  have names := w075803.w150153.w822444 (fun α : σ × Bool => p ^ (j α.1 + 1))
    (fun _ => (Fact.out : p.Prime).two_le.trans (Nat.le_self_pow (by omega) p)) idx
  have w572015 := w095198 hE (k := fun α => j α.1 + 1) fun α => hj α.1
  obtain ⟨g, hg⟩ := conj' names.1 w572015.1 (w063112.w664926 names w572015)
  exact ⟨ι, g, fun _ _ _ _ h => hc (Nat.pair_eq_pair.1 h).1,
    fun β b => funext fun ω => congrFun (congrFun hg ω) (β, b)⟩

omit [Fact p.Prime] in
theorem w689074 {ι ι' : ℕ ↪ ℕ} (h : ∀ l l', ι l ≠ ι' l') (q q' d d' : ℕ) :
    Disjoint (w490805 q ι d) (w490805 q' ι' d') :=
  Finset.disjoint_left.2 fun _ hx hx' => by
    obtain ⟨l, -, rfl⟩ := Finset.mem_image.1 hx
    obtain ⟨l', -, e⟩ := Finset.mem_image.1 hx'
    exact h l l' (congrArg Prod.snd e).symm

variable {m : ℕ}
theorem w616397 {a : w617383 p m} {l : ℕ} (h : a l = 1) : w820074 a :=
  w201716.2 fun zero => by
    have := DFunLike.congr_fun zero l
    simp [w135277, h, w117678, ZMod.val_one_eq_one_mod,
      Nat.mod_eq_of_lt (Nat.one_lt_pow m.succ_ne_zero (Fact.out : p.Prime).one_lt)] at this

theorem w070819 (y : ZMod (p ^ (m + 1))) : w820074 (v663444 0 + y • v663444 1 : w617383 p m) :=
  w616397 (l := 0) (by simp [v663444])

theorem w470982 : w820074 (v663444 1 : w617383 p m) :=
  w616397 (l := 1) (by simp [v663444])

end w357961.w560388
