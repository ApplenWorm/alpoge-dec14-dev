import P.M36303
import P.M01085
import P.M09020

open w217432 v790910 w239205.T w242173.K w123946 w892023 Matrix Module

noncomputable section
namespace w357067.w664428

variable {e : w340002 →+* ℂ} {ε : ℚ → w340002}

theorem w152963 {L : w870640} {p q : ℕ} [Fact p.Prime] {ι : w340002 →+* PadicAlgCl p} {γ : v419327 L} (f : w963085 ι q γ.1)
    (r : ℕ) : w963085 ι (q ^ r) (γ ^ r).1 := fun z m => by
  obtain ⟨R, F, _, _, _, ρ, -, hR, hρ, -⟩ := w663529.v485645 ι
  obtain ⟨x, rfl⟩ : ∃ x : R, x = z := ⟨⟨z, (hR _).2 m⟩, rfl⟩
  obtain ⟨y', a, b⟩ : ∃ y' : R, (γ ^ r).1 x = y' ∧ ρ y' = ρ x ^ q ^ r := by
    induction r with
    | zero => exact ⟨x, by simp, by simp⟩
    | succ r k =>
      obtain ⟨y, a, b⟩ := k
      obtain ⟨y', a', b'⟩ := K.w751077 hR hρ f y
      exact ⟨y', by rw [pow_succ', Subgroup.coe_mul, RingAut.mul_apply, a, a'],
        by rw [b', b, ← pow_mul, pow_succ]⟩
  have := (hρ (y' - x ^ q ^ r)).1 (by rw [map_sub, map_pow, b, sub_self])
  rwa [AddSubgroupClass.coe_sub, SubmonoidClass.coe_pow, ← a] at this

theorem w209804 {n : Type} [Fintype n] [DecidableEq n] {L : w870640} [NumberField L] (Y : Ab L e ε n) {p : ℕ}
    [Fact p.Prime] {ι : w340002 →+* PadicAlgCl p} (t : p ≠ 2)
    (u : ∀ γ : v419327 L, w963085 ι 1 γ.1 → ∀ j, w073952 Y.Φ γ (2 ^ j)) : ∃ (F : Type) (_ : Field F) (E : ℚ → F)
      (θ : w811617 n → F), w357067.K.w392597 E θ ∧ (2 : F) ≠ 0 ∧ w359708 2 θ ∧ ∀ (τ : v419327 L) q, q ≠ 0 → w963085 ι q τ.1 →
        w073952 Y.Φ τ (2 * 4 ^ 2) → ∀ a a' : w811617 n, Y.Φ τ a = a' →
          ∃ c, ∀ b, w123946.w972854 4 E θ a b ^ q = c * w123946.w972854 4 E θ a' b := by
  have h := K.w869264 Y.w457948
  obtain ⟨R, F, _, _, _, ρ, -, hR, hρ, -⟩ := w663529.v485645 ι
  obtain ⟨a₀, -, m₀, w382937⟩ := w274670 Y.w691979 Y.w457948 (fun d => t ((Nat.prime_dvd_prime_iff_eq Fact.out Nat.prime_two).1 d))
    ι u
  have p₀ := norm_pos_iff.2 ((_root_.map_ne_zero ι).2 m₀)
  obtain ⟨ϑ, hθ⟩ : ∃ ϑ : w811617 n → R, ∀ a, Y.θ a = Y.θ a₀ * ϑ a := ⟨fun a => ⟨Y.θ a / Y.θ a₀, (hR _).2 (by
    rw [map_div₀, norm_div, div_le_one p₀]; exact (w382937 a).1)⟩, fun a => (mul_div_cancel₀ _ m₀).symm⟩
  obtain ⟨w, hw⟩ : ∃ w : ℚ → R, ∀ s, ε s = w s := ⟨fun s => ⟨ε s, (hR _).2 (K.w295732 h s).le⟩, fun _ => rfl⟩
  have k := K.w244520 ρ h m₀ hw hθ
  have s : w359708 2 fun a => ρ (ϑ a) := fun a => (w382937 a).2.imp fun b o => ⟨o.1, fun z => by
    have := o.2
    rw [hθ (a + b), map_mul, norm_mul, mul_eq_left₀ p₀.ne'] at this
    exact ((hρ _).1 z).ne this⟩
  refine ⟨F, _, _, _, k, K.w191815 (p := p) t, s, fun τ q q₀ f fx a a' v => ?_⟩
  obtain ⟨x, v₁, v₂⟩ : ∃ x : w811617 n → w529675 n 4 → R,
      (∀ a b, w123946.w972854 4 (fun s => ρ (w s)) (fun a => ρ (ϑ a)) a b = ρ (x a b)) ∧
        ∀ a b, w123946.w972854 4 ε Y.θ a b = Y.θ a₀ * x a b :=
    ⟨fun a b => w (w419095 (w837989 b) (4 • a)) * ϑ (4 • a + w837989 b), fun a b => (map_mul ρ _ _).symm, fun a b => by
      rw [w123946.w972854, hw, hθ (4 • a + w837989 b), mul_left_comm, MulMemClass.coe_mul]⟩
  obtain ⟨y, hy⟩ := w098012 Y fx v
  simp only [v₁]
  refine (K.w388169 hR hρ q₀ f (κ := y * Y.θ a₀ / τ.1 (Y.θ a₀)) (fun b => ?_)
    (by simpa only [v₁] using K.w997872.w020192 k s a) (by simpa only [v₁] using K.w997872.w020192 k s a')).imp
    fun _ => And.right
  have := hy b
  rw [v₂, v₂, map_mul] at this
  rw [div_mul_eq_mul_div, eq_div_iff ((_root_.map_ne_zero _).2 m₀), mul_comm, this, mul_assoc]

end w357067.w664428
