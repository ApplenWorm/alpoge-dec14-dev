import P.M80223
import P.M76441
set_option autoImplicit false
noncomputable section
namespace w581521.w569026.w725121
open Matrix w581521.L w581521.w926680 w581521.w964983.P w581521.w569026.w708367 w810138.w250134 MvPolynomial
open W (w137743 w093127 w039537 v699051 w748115 w921278 w213904 w739545 w467740 w409063 w225675 w997872 v426578 Int v658437 v413262 w134706)
open w964983 (v930430 v376252 w731612)
variable {D : w063846} {κ κ' : Type} {β β' : ℝ}

theorem w307819 {x : κ → ℂ} {x' : κ' → ℂ} (h : v413262 β x) (l : β ≤ β') (n : x' ≠ 0) (e : ∀ i, ∃ j, x' i = x j) : v413262 β' x' :=
  ⟨n, h.2.imp fun _ a => ⟨a.1, fun i => (e i).elim fun j q => q ▸ w581521.W.w249835.mono (a.2 j) l⟩⟩
theorem w441847 {M : ℕ} (p : 0 < M) (d : 3 ∣ M) : w816164 D (D.w499190 M) (M ^ D.n ^ 2) := by
  haveI : NeZero M := ⟨p.ne'⟩
  have l : D.w499190 M ≤ D.w499190 3 := Subgroup.closure_mono fun _ h => ⟨h.1, fun i j => (Int.natCast_dvd_natCast.2 d).trans (h.2 i j)⟩
  have e : D.w499190 M ⊓ D.w499190 3 = (GeneralLinearGroup.map (Int.castRingHom (ZMod M))).ker ⊓ D.w499190 3 := Subgroup.ext fun γ =>
    and_congr_left fun i => ((w229411 D M).1 γ).trans ((and_iff_right (v905798 i)).trans (w234091.w014140.trans (by
      rw [Matrix.map_one _ (map_zero _) (map_one _)]; exact ⟨fun h => Units.ext h, fun h => congrArg Units.val h⟩)))
  rw [w816164, ← Subgroup.inf_relIndex_right, e, Subgroup.inf_relIndex_right, Subgroup.relIndex_ker]
  refine ⟨l, Nat.card_pos, (Nat.card_le_card_of_injective (β := Fin D.n → Fin D.n → ZMod M) (fun g => g.1.1)
    fun _ _ h => Subtype.ext (Units.ext h)).trans_eq ?_⟩
  simp [← pow_mul, pow_two]
theorem w128737 : w529196 := fun w992991 w606759 D₀ y₀ t₀ C n => by
  obtain ⟨c₁, ⟨w₀, η⟩, ⟨w579066, w512593⟩, h1⟩ := w992991 D₀ y₀ t₀ C n
  obtain ⟨_, _, _, _, _, _, C'⟩ := C
  obtain ⟨c₂, _, -, h2⟩ := w606759 η w512593 D₀ y₀ t₀ C'.cut n
  obtain ⟨a₁, p1⟩ : w497977 fun W => W + (W + W ^ n ^ 2) ^ c₂ := by pb
  obtain ⟨a₂, p2⟩ : w497977 fun W => (W ^ a₁ + (W + W ^ a₁ + (W ^ a₁) ^ c₂) ^ c₁ + 2) ^ c₂ := by pb
  beta_reduce at p1 p2
  refine ⟨a₁ + a₂, w₀, w579066, fun D ι X t s hn b E M w B m0 w894543 ⟨k, hk⟩ => ?_⟩
  have w456038 : k ≤ w := hk ▸ Nat.le_mul_of_pos_left k w579066
  have q : ∀ W, X + M + w + 2 ≤ W → W + (X + M ^ D.n ^ 2 + w + 2) ^ c₂ ≤ W ^ a₁ := fun W l => le_trans (by
    have : M ^ D.n ^ 2 ≤ W ^ n ^ 2 := by gcongr <;> omega
    exact Nat.add_le_add_left (Nat.pow_le_pow_left (by omega) _) _) (p1 W (by omega))
  obtain ⟨W, hW⟩ : ∃ W, W = X + M + w + B + 2 := ⟨_, rfl⟩
  have w087246 := q W (by omega)
  obtain ⟨F, hF⟩ := h1 D ι X t s hn b E M k (W ^ a₁) ((W ^ a₁) ^ c₂) m0 w894543
  obtain ⟨r, z, w', v, w617143, w020316, w209388, w574720, w251368⟩ := h2 D ι X t s hn b E _ _ _ w _ F (w441847 m0 w894543) (by omega) (by positivity) (hk ▸ hF)
  refine ⟨r, z, w', v, w617143, ⟨fun i => w484330.1 (w020316.1 i), fun f h => w020316.2 f (w484330.2 h)⟩, w209388.trans ((Nat.le_add_left _ _).trans
    ((q _ le_rfl).trans (Nat.pow_le_pow_right (by omega) (by omega)))), w574720, fun l y u e x v0 z0 =>
      w307819 (w251368 l y (w921753 u (by omega)) e (w871686 x (by omega)) v0) ?_ z0 fun i => ⟨some i, rfl⟩⟩
  have : (W ^ a₁ + (X + M + k + W ^ a₁ + (W ^ a₁) ^ c₂ + 2) ^ c₁ + 2) ^ c₂ ≤ (X + M + w + B + 2) ^ (a₁ + a₂) :=
    hW ▸ le_trans (by gcongr (_ + ?_ ^ _ + _) ^ _; omega) ((p2 W (by omega)).trans (Nat.pow_le_pow_right (by omega) (by omega)))
  exact mod_cast this

end w581521.w569026.w725121
