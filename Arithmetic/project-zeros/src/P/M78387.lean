module
public import P.M03594
import P.M30734

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300

open w883580 w357961 w357961.w080701 w903466

section Box

variable (N : ℕ) {σ : Type} [Fintype σ] [DecidableEq σ] (ch : Finset σ) (q q' w856897 : σ → ℕ)

def w686745 (k : σ × Fin N) : ℕ := if k.1 ∈ ch then q' k.1 else q k.1

variable [∀ α, NeZero (q α)] [∀ α, NeZero (q' α)] [∀ α, NeZero (w856897 α)]

instance w296218 (k : σ × Fin N) : NeZero (w686745 N ch q q' k) :=
  ⟨by unfold w686745; split_ifs <;> exact NeZero.ne _⟩

def w967665 (b : ∀ k : σ × Fin N, ZMod (w686745 N ch q q' k)) : w121170 N ch q q' :=
  (fun k => ((b k.1).val : ZMod (q' k.1.1)), fun k => ((b k.1).val : ZMod (q k.1.1)))

omit [∀ α, NeZero (w856897 α)] in
theorem w718299 : Function.Injective (w967665 N ch q q') := by
  intro b b' w917417
  funext k
  apply ZMod.val_injective
  by_cases h : k.1 ∈ ch
  · have h1 := congrArg (fun x : w121170 N ch q q' => (x.1 ⟨k, h⟩).val) w917417
    simp only [w967665, ZMod.val_natCast] at h1
    have hq : w686745 N ch q q' k = q' k.1 := by simp [w686745, h]
    rwa [Nat.mod_eq_of_lt ((ZMod.val_lt (b k)).trans_eq hq),
      Nat.mod_eq_of_lt ((ZMod.val_lt (b' k)).trans_eq hq)] at h1
  · have h1 := congrArg (fun x : w121170 N ch q q' => (x.2 ⟨k, h⟩).val) w917417
    simp only [w967665, ZMod.val_natCast] at h1
    have hq : w686745 N ch q q' k = q k.1 := by simp [w686745, h]
    rwa [Nat.mod_eq_of_lt ((ZMod.val_lt (b k)).trans_eq hq),
      Nat.mod_eq_of_lt ((ZMod.val_lt (b' k)).trans_eq hq)] at h1

theorem w979471 :
    Fintype.card (∀ k : σ × Fin N, ZMod (w686745 N ch q q' k)) = Fintype.card (w121170 N ch q q') := by
  simp only [Fintype.card_pi, Fintype.card_prod, ZMod.card]
  rw [← Fintype.prod_subtype_mul_prod_subtype (fun k : σ × Fin N => k.1 ∈ ch)]
  congr 1
  · exact Finset.prod_congr rfl fun k _ => by simp [w686745, k.2]
  · exact Finset.prod_congr rfl fun k _ => by simp [w686745, k.2]

theorem w866295 : Function.Bijective (w967665 N ch q q') :=
  (Fintype.bijective_iff_injective_and_card _).2 ⟨w718299 N ch q q', w979471 N ch q q'⟩

theorem w466073 (Z : w131897 → ∀ k : σ × Fin N, ZMod (w686745 N ch q q' k)) (w512847 : w369767 Z) :
    w369767 fun o => w967665 N ch q q' (Z o) :=
  w352282.w879404 w512847 (w866295 N ch q q')

def w918634 {w : w178017} (y : w889322 w (∀ k : σ × Fin N, ZMod (q k.1))) (ρ : ℝ≥0) :
    w889322 w (∀ k : σ × Fin N, ZMod (w686745 N ch q q' k)) :=
  (w303964 N ch q q' w856897 y ρ).v663963 (w967665 N ch q q') (w466073 N ch q q')

theorem w479969 {w : w178017} (y : w889322 w (∀ k : σ × Fin N, ZMod (q k.1))) (ρ : ℝ≥0)
    (C : w131897 → w546849 N ch q w856897) (Z : w131897 → ∀ k : σ × Fin N, ZMod (w686745 N ch q q' k)) (h : w369767 (v908891 C Z)) :
    (w918634 N ch q q' w856897 y ρ).Y Z =
      w831599 Z (y.Y (fun o => w162626 N ch q q' w856897 (C o, w967665 N ch q q' (Z o))) ⊞₂ ρ • w851296 w.A.tow058570 C) := by
  have hK : w369767 (v908891 C fun o => w967665 N ch q q' (Z o)) :=
    w352282.w879404 h (Function.bijective_id.prodMap (w866295 N ch q q'))
  show (w303964 N ch q q' w856897 y ρ).Y (fun o => w967665 N ch q q' (Z o)) = _
  rw [w303964, w889322.w636330 _ C _ hK,
    w542026 (Z := fun o => w967665 N ch q q' (Z o)) (Z' := Z) (fun ω ω' e => by simp only [e])
      (fun ω ω' e => w718299 N ch q q' e)]
  rfl

end Box

theorem w493386 (hH : w416668) : ∃ c : ℕ, ∀ (w : w178017), w595660 w.A →
    ∀ (sc : w816080) (g : w566519) (S z : ℝ), w698470 c sc g S z →
    ∀ (σ : Type) [Fintype σ] [DecidableEq σ] (N : ℕ) (a : σ → ℕ → ℝ → ℝ≥0) (q Ω : σ → ℕ)
      [∀ α, NeZero (q α)], Frame c sc g S z N a q Ω →
    ∀ (J : ∀ α, w.w514595 sc (q α) (a α)) (M : σ → ℕ), (∀ α, (q α : ℝ) * (g.β * sc.T) ^ c ≤ M α) →
      (∀ α, Real.log (M α) + z ≤ sc.T / 2) →
      (∀ α (Q : ℕ) [NeZero Q], M α ≤ Q → Q ≤ M α * q α → Nonempty (w.w514595 sc Q (a α))) →
    ∀ (ch : Finset σ) (q' : σ → ℕ) [∀ α, NeZero (q' α)],
      (∀ α ∈ ch, (5 : ℝ) ^ sc.n * sc.T ^ c ≤ q' α) → (∀ α ∈ ch, (q' α : ℝ) * (g.β * sc.T) ^ (2 * c) ≤ q α) →
    ∀ (ζ' : ∀ α, α ∈ ch → w551197 w sc (q' α) (a α)),
      (∀ α (h : α ∈ ch) (X : w131897 → ZMod (q' α)), w369767 X →
        |w225675 ((ζ' α h).Y X) ^ 2 - w081091 sc.n (a α) (a α)| ≤ 1 / sc.T) →
    ∀ (y : w889322 w (∀ k : σ × Fin N, ZMod (q k.1))) (R D o ε : ℝ),
      (∀ X : w131897 → ∀ k : σ × Fin N, ZMod (q k.1), w369767 X → w.v090508 (y.Y X) R D o ∧
        dist (y.Y X) (w.w300709 N J fun k ω => X ω k) ≤ ε * Real.sqrt ((Fintype.card σ * N : ℕ) : ℝ)) →
      1 ≤ R → R ≤ sc.T → 0 ≤ D → D ≤ g.β * sc.T → 0 ≤ o → o ≤ (S ^ 10)⁻¹ → 0 ≤ ε → ε ≤ 1 →
    ∃ (w856897 : σ → ℕ) (_ : ∀ α, NeZero (w856897 α)),
      (∀ α ∈ ch, ∀ P ∈ sc.ω.S, Nat.Coprime (w856897 α) P) ∧
      (∀ α ∈ ch, (w856897 α : ℝ) * q' α * (g.β * sc.T) ^ (2 * c) ≤ q α) ∧
      (∀ α ∈ ch, Real.log (q α) - Real.log (q' α) - (2 * c + 1) * Real.log (g.β * sc.T) ≤ Real.log (w856897 α)) ∧
      ∀ Z : w131897 → (∀ k : σ × Fin N, ZMod (w686745 N ch q q' k)), w369767 Z →
        dist ((w918634 N ch q q' w856897 y (S ^ 10).toNNReal).Y Z)
            (((w889322.box (w889322.v361912 fun k : {k : σ × Fin N // k.1 ∈ ch} => (ζ' k.1.1 k.2).tow889322)
              (w889322.v361912 fun k : {k : σ × Fin N // k.1 ∉ ch} => (J k.1.1).tow889322)).v663963
              (w967665 N ch q q') (w466073 N ch q q')).Y Z) ≤
          (ε + S ^ 10 * sc.T ^ (-(1 / 4 : ℝ))) * Real.sqrt ((Fintype.card σ * N : ℕ) : ℝ) ∧
        w.v090508 ((w918634 N ch q q' w856897 y (S ^ 10).toNNReal).Y Z)
          (2 * R + S ^ 11 * Real.sqrt ((Fintype.card σ * N : ℕ) : ℝ) * Real.log sc.T)
          (D - N * ∑ α ∈ ch, w942090 sc.n (a α) *
              (Real.log (q α) - Real.log (q' α) - (2 * c + 1) * Real.log (g.β * sc.T)) +
            ((Fintype.card σ * N : ℕ) : ℝ) * g.β * (20 * ε * sc.n * z ^ 2 + 10 / z))
          (o + 2 / sc.T) := by
  obtain ⟨c, hc⟩ := w787682 hH
  refine ⟨c, fun w hw sc g S z hM σ _ _ N a q Ω _ hF J M hM₁ hM₂ w188905 ch q' _ hq₁ hq₂ ζ' hζ y R D o ε hy
    hR₁ hR₂ w731726 w027689 ho₁ ho₂ hε₁ hε₂ => ?_⟩
  obtain ⟨w856897, w815254, h₁, h₂, h₃, h₄⟩ := hc w hw sc g S z hM σ N a q Ω hF J M hM₁ hM₂ w188905 ch q' hq₁ hq₂ ζ' hζ y R D
    o ε hy hR₁ hR₂ w731726 w027689 ho₁ ho₂ hε₁ hε₂
  exact ⟨w856897, w815254, h₁, h₂, h₃, fun Z w512847 => h₄ _ (w466073 N ch q q' Z w512847)⟩

end w920300
