import P.M54188
import P.M63997

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace w581521.w209888.w795441
open Matrix w581521.Z.v080436 w771673
open w581521.w234091 (w912113 w303234)
open w581521.w964983.P (w963817 v834731)
open w581521.H (v481252)
open W (w039537)
open w810138.F (w357546)
variable {D D₁ : w063846} {ι : w271790 D D₁} {s M : ℕ} {τ : Fin s → w427199 D₁.n ℚ} {x y : w295602 D.n ℝ}
def v024928 (ι : w271790 D D₁) (τ : Fin s → w427199 D₁.n ℚ) : w508236 D.n := (w647417 τ).comap ι.mulVecLin
theorem w700208 : y ∈ w398963 (v024928 ι τ) ↔ ∀ j, v481252 D₁ (τ j) (w039537 ι y) = w039537 ι y := by
  rw [← w415315, L.w990276, L.w990276]
  refine forall_congr' fun φ => ?_
  rw [show φ ∘ w039537 ι y = ι *ᵥ (φ ∘ y) from funext fun i => by simp [w039537, mulVec, dotProduct, ← Rat.smul_def]]
  rfl
theorem w384715 (b : ∀ a, ι * ad D.L ℚ a = ad D₁.L ℚ (ι *ᵥ a) * ι) (i : ∀ j, D₁.v463352 D₁ (τ j)) (m : x ∈ D.X) (m₁ : w039537 ι x ∈ D₁.X)
    (h : ∀ j, v481252 D₁ (τ j) (w039537 ι x) = w039537 ι x) :
    D.w668408 (v024928 ι τ) x ∧ D.v460018 (v024928 ι τ) x = {y ∈ D.X | ∀ j, v481252 D₁ (τ j) (w039537 ι y) = w039537 ι y} :=
  ⟨⟨m, fun v a v' a' => show ι *ᵥ ad D.L ℚ v *ᵥ v' ∈ w647417 τ by
    rw [mulVec_mulVec, b, ← mulVec_mulVec]; exact (w500940 i m₁ h).2.1 _ a _ a', w700208.2 h⟩,
    Set.ext fun _ => and_congr_right fun _ => (Submodule.sub_mem_iff_left _ (w700208.2 h)).trans w700208⟩
theorem w657456 (cn : w964983.w731612) (ch : v783488.w832119) (w925231 : w006228) (al : w655437) (w303567 : w810138.F.w513889) (p2 : w810138.F.w260135) (S : w911996) : w878787 S := by
  intro w456816 ta re w007793 D cr
  have w233073 : W.v699051 D := let ⟨_, _, _, _, _, _, _, _, d⟩ := cr; d.cut.w996675.1
  obtain ⟨n, c₁, ta⟩ := ta D w233073
  obtain ⟨c₂, r, z, w456816⟩ := w456816 D cr (n + D.n)
  obtain ⟨w₀, E₀, -⟩ := (w456816 D 1 ((w825663 D.L ℤ).det.natAbs + 3) 3 w233073 (by omega) ⟨⟨1, one_pos, by omega, fun i j => by
    rw [one_apply]; split_ifs <;> rfl⟩, rank_one.trans (Fintype.card_fin _), fun x => by simp, fun y m => Set.mem_of_eq_of_mem (w129485 y) m, by
    push_cast; omega, fun v _ => Submodule.subset_span ⟨1, v, fun _ => by simp, by simp⟩⟩ three_pos dvd_rfl (by omega)).1
  generalize ((w825663 D.L ℤ).det.natAbs + 3 + 2) ^ c₂ = Δ at E₀
  refine ⟨Δ + (3 + c₁ * 2) * D.n ^ 2 + (2 * n * w₀ + (c₁ + 3) * c₂) * W.v426578 D ^ 2, fun y U B M₀ a d w382937 m0 w894543 => ?_⟩
  obtain ⟨D₁, ι, X, N, s, τ, s₁, n₁, w910061, sz, w314287, ht, hU, ex⟩ := ta y U B a d w382937
  obtain rfl : U = v024928 ι τ := Submodule.ext fun v => (hU v).trans w308428.symm
  obtain ⟨w, E, -⟩ := (w456816 D₁ ι (X + 3) 3 s₁ (by omega) ⟨w910061.1.imp fun _ p => ⟨p.1, by omega, p.2.2⟩, w910061.2.1, w910061.2.2.1, w910061.2.2.2.1,
    w910061.2.2.2.2.1.trans (by push_cast; omega), w910061.2.2.2.2.2⟩ three_pos dvd_rfl (by omega)).1
  obtain ⟨e, j, e0, en, w271445, re⟩ := re D D₁ ι X X w233073 s₁ w910061
  obtain ⟨c, -⟩ := ch D₁
  obtain ⟨M, hM⟩ : ∃ M, M = 3 * N ^ 2 * M₀ := ⟨_, rfl⟩
  have M0 : 0 < M := by rw [hM]; positivity
  have w654583 : 3 ∣ M := hM ▸ w894543.mul_left _
  obtain ⟨_, θ, 𝒯, b⟩ := w925231 D M M0 w654583
  obtain ⟨K, G⟩ := w161120 b
  have A := al D M _ θ 𝒯 M0 w654583 b
  have I := fun j => w971319 (ht j).2.2.1.isUnit (ht j).1.1 (ht j).1.2
  have l : ∀ j, ∀ γ ∈ D₁.w499190 M, ∃ β ∈ D₁.w499190 3, τ j * w430843 γ = w430843 β * τ j := fun j γ g => by
    obtain ⟨P, P', p, p'⟩ := (ht j).2.2.2
    obtain ⟨S, s1, s2⟩ := w358394 (I j) ⟨_, p.trans (Nat.cast_smul_eq_nsmul _ _ _)⟩ ⟨_, p'.trans (Nat.cast_smul_eq_nsmul _ _ _)⟩
      ⟨_, hM⟩ (w751940 g)
    obtain ⟨β, w747348, w583709⟩ := w728312 (w846888 (w846888 (I j) (w287438 g)) (w886663 (I j))) s1 s2
    exact ⟨β, w747348, by rw [w583709, nonsing_inv_mul_cancel_right _ _ (w823828 (I j))]⟩
  obtain ⟨T, u, v⟩ := w848087 I l cn c E w654583
  have im := w910061.2.2.2.1
  have up : ∀ β ∈ D.w499190 M, ∃ β₁ ∈ D₁.w499190 3, (∀ x, w039537 ι (v089970 β x) = v089970 β₁ (w039537 ι x)) ∧ ∀ j, ∃ ε ∈ D₁.w499190 3, ∀ x,
      v481252 D₁ (τ j) (v089970 β₁ x) = v089970 ε (v481252 D₁ (τ j) x) := fun β g => by
    obtain ⟨β₁, p, q⟩ := ex M M0 w654583 β g
    refine ⟨β₁, w912113 w654583 p, fun x => ?_, fun j => (l j β₁ p).imp fun ε t => ⟨t.1, fun x => ?_⟩⟩
    · rw [← w442933, ← w442933]
      exact (mulVec_mulVec _ _ _).trans ((congrArg (· *ᵥ x) ((L.w932100 _ _).symm.trans ((congrArg w343542 q).trans (L.w932100 _ _)))).trans
        (mulVec_mulVec _ _ _).symm)
    · rw [← w442933, ← w442933, ← w873907, t.2, w873907]
  have h := w700208.1 a.2.2
  have ws := (w384715 w910061.2.2.1 I a.1 (im y a.1) h).2
  have w622489 : ∀ x, x ∈ {x ∈ D.X | ∀ f ∈ (fun f x => j x ^ (w + w) * f (w039537 ι x)) '' T, f x = 0} ↔ x ∈ D.X ∧ w039537 ι x ∈ w381933 τ := fun x =>
    and_congr_right fun m => by
      rw [← v, Set.forall_mem_image]
      exact ⟨fun p => ⟨im x m, fun f q => (mul_eq_zero.1 (p q)).resolve_left (pow_ne_zero _ (w271445 x m))⟩,
        fun p f q => mul_eq_zero_of_right _ (p.2 f q)⟩
  obtain ⟨t1, t2⟩ := A ⊤ D.y₀ ⟨w964983.P.w350410, fun _ _ _ _ => trivial, fun _ _ => L.w889875⟩
  rw [show w059429 (D.w499190 M) (D.v460018 ⊤ D.y₀) = D.X from Set.Subset.antisymm (by rintro _ ⟨γ, g, y, n, rfl⟩; exact w308752 g n.1)
    fun y n => w884074 ⟨n, L.w889875⟩] at t1 t2
  replace t2 : w810138.F.dim D.X (w357546 θ) D.X = W.v426578 D := by rw [t2, w063846.w457948, inf_eq_right.2 fun _ _ => L.w889875]; rfl
  obtain ⟨-, -, -, w579066, wd⟩ := E.pos
  refine fun k => w322209 (w007793 _ _ _ θ 𝒯 _ K G _ _ (e * (w + w)) w₀ (Δ * M ^ D.n ^ 2) _ t1 (fun k f a => by_contra fun n => ?_)
    (Set.image_subset_iff.2 fun f q => re _ (w912113 w654583) _ (w912113 w654583) (ex M M0 w654583) _ f (u q)) (by positivity) E₀.pos.2.2.2.1
    (fun y n => ?_) k) (w618240 (w912113 ⟨_, hM.trans (mul_comm _ _)⟩)) (fun x m => ⟨_, ⟨(A _ _ (L.w115923 a)).2,
      ⟨(A _ _ (L.w115923 a)).1, ?_⟩, fun W ⟨w785121, le⟩ ge => ?_⟩, w884074 m⟩) (Nat.mul_le_mul_right _ ?_)
  · refine (E₀.dim M k _ f M0 a (Fintype.linearIndependent_iff.2 fun t e => congrFun (by_contra fun t0 => n ⟨t, t0, fun y m =>
      (Finset.sum_apply (⟨y, m⟩ : D.X) Finset.univ fun i => t i • fun y : D.X => f i y).symm.trans (congrFun e _)⟩))).not_gt ?_
    rw [t2]; exact Nat.lt_succ_self _
  · obtain ⟨a, a0⟩ := Function.ne_iff.1 fun e : z D 3 y = 0 => (E₀.w030417 y n).elim fun a h => h.1 (by rw [e, dotProduct_zero])
    exact ⟨_, w618240 (w912113 w654583) (E₀.w357546 a), a0⟩
  · rintro _ ⟨β, g, x, n, rfl⟩
    obtain ⟨β₁, p, q, t⟩ := up β g
    refine (w622489 _).2 ⟨w308752 g n.1, im _ (w308752 g n.1), fun j => ?_⟩
    obtain ⟨ε, t1, t2⟩ := t j
    exact ⟨ε * β₁⁻¹, mul_mem t1 (inv_mem p), by rw [q, t2, (ws.subset n).2, w963817, w303234]⟩
  · haveI : Countable (w427199 D₁.n ℤ) := inferInstanceAs (Countable (Fin D₁.n → Fin D₁.n → ℤ))
    haveI : Countable (w473129 D₁.n) := Units.val_injective.countable
    obtain ⟨_, ⟨γ, ⟨g, -⟩, rfl⟩, sub⟩ := w361913 w303567 p2 b.model w785121 ((Set.to_countable {γ : Fin s → w473129 D₁.n | (∀ j, γ j ∈ D₁.w499190 3) ∧
        ∃ y ∈ D.X, ∀ j, v481252 D₁ (w430843 (γ j) * τ j) (w039537 ι y) = w039537 ι y}).image fun γ => w059429 (D.w499190 M)
          {y ∈ D.X | ∀ j, v481252 D₁ (w430843 (γ j) * τ j) (w039537 ι y) = w039537 ι y}) (by
      rintro _ ⟨γ, ⟨g, y, n, e⟩, rfl⟩
      obtain ⟨p, q⟩ := w384715 w910061.2.2.1 (fun j => w846888 (w287438 (g j)) (I j)) n (im y n) e
      beta_reduce
      rw [← q]
      exact (A _ _ (L.w115923 p)).1.1) fun y n => by
      obtain ⟨p, -, q⟩ := (w622489 y).1 (le n)
      choose γ g e using q
      have : ∀ j, v481252 D₁ (w430843 (γ j)⁻¹ * τ j) (w039537 ι y) = w039537 ι y := fun j => by rw [w873907, e, w442933, w303234]
      exact ⟨_, ⟨fun j => (γ j)⁻¹, ⟨fun j => inv_mem (g j), y, p, this⟩, rfl⟩, w884074 ⟨p, this⟩⟩
    obtain ⟨β, u, x', n, e'⟩ := sub (ge (w884074 (w250030 a.1)))
    obtain ⟨β₁, p, q, t⟩ := up β u
    refine sub.trans ?_
    rintro _ ⟨β', u', y', n', rfl⟩
    refine ⟨β' * β⁻¹, mul_mem u' (inv_mem u), _, ws.superset ⟨w308752 u n'.1, fun j => ?_⟩, by rw [w963817, w303234]⟩
    obtain ⟨ε, t1, t2⟩ := t j
    have k : ∀ y, v481252 D₁ (w430843 (γ j) * τ j) y = y → v089970 (β₁ * γ j) (v481252 D₁ (τ j) y) = v089970 β₁ y := fun y a => by
      rw [w963817, ← w442933 (γ j), ← w873907, a]
    rw [q, t2, w403989 t1 (mul_mem p (g j)) (w430380 (I j) (im _ n.1)) (by rw [← t2, k _ (n.2 j), ← q, ← e', h j]), k _ (n'.2 j)]
  · obtain ⟨Y, hY⟩ : ∃ Y, Y = B + M₀ + 2 := ⟨_, rfl⟩
    have p : ∀ k, k + 1 ≤ Y ^ k := fun k => Nat.lt_pow_self (by omega)
    have q : X + N ≤ Y ^ c₁ := sz.trans (Nat.pow_le_pow_left (by omega) _)
    have w501625 : 6 ≤ Y ^ 3 := le_trans (by norm_num) (Nat.pow_le_pow_left (show 2 ≤ Y by omega) 3)
    have q' : w ≤ Y ^ ((c₁ + 3) * c₂) := by
      rw [pow_mul, pow_add]; exact le_trans (by omega) (wd.trans (Nat.pow_le_pow_left (by nlinarith) _))
    rw [t2, ← hY, pow_add, pow_add, pow_mul, pow_mul Y (_ + _), pow_add, pow_add, pow_mul Y c₁, hM, mul_right_comm 3]
    refine Nat.mul_le_mul (Nat.mul_le_mul (by linarith [p Δ]) (Nat.pow_le_pow_left (Nat.mul_le_mul ?_
      (Nat.pow_le_pow_left (by omega) _)) _)) (Nat.pow_le_pow_left (le_trans ?_ (Nat.mul_le_mul (p _) q')) _)
    · rw [pow_succ]; exact Nat.mul_le_mul (p 2) (by omega)
    · nlinarith [Nat.mul_le_mul_right ((w + w) * w₀) (en.trans n₁)]

end w581521.w209888.w795441
