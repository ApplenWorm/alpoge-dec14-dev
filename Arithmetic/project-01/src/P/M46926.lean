import P.M15612
import P.M01202

namespace w595962

open Matrix w242173.K w123946 w892023 w217432 w123946.w136695 Polynomial w357067 w357067.K w357067.K.w997872

theorem w826864 {L : w870640} [NumberField L] {e E g} (X : Ab L e E (Fin g))
    {p : ℕ} [Fact p.Prime] {ε : w340002 →+* PadicAlgCl p} (t : p ≠ 2)
    {r : ℕ} (r₀ : r ≠ 0) (w763354 : 8 ∣ r) (u : w161820 ε fun b : w529675 (Fin g) r => X.θ (w837989 b)) :
    ∃ (F : Type) (_ : Field F) (_ : CharP F p) (E' : ℚ → F) (θ' : w811617 (Fin g) → F), w392597 E' θ' ∧
      w359708 2 θ' ∧ w841992 E' ∧ ∀ τ q, q ≠ 0 → w963085 ε q τ.1 → w073952 X.Φ τ 32 → ∀ a a' : w811617 (Fin g), X.Φ τ a = a' →
        ∃ c, ∀ b, w972854 4 E' θ' a b ^ q = c * w972854 4 E' θ' a' b := by
  have h := w869264 X.w457948
  obtain ⟨R, F, _, _, _, ρ, -, hR, hρ, -⟩ := w663529.v485645 ε
  obtain ⟨m, ϑ, m0, hθ, w794211⟩ := w032864 hR hρ t h w763354 r₀ u
  let w (s : ℚ) : R := ⟨E s, (hR _).2 (w295732 h s).le⟩
  have k := w244520 ρ h (e := w) m0 (fun _ => rfl) hθ
  have t' := w191815 (F := F) t
  have s := k.v657442 t' w763354 r₀ w794211
  have un {x : R} : ρ x ≠ 0 ↔ ‖ε x‖ = 1 := by
    rw [Ne, hρ, not_lt, ((hR _).1 x.2).ge_iff_eq]
  have k' : w392597 (fun s => ε (E s)) fun a => ε (ϑ a) := w244520 (ε.comp R.subtype) h (e := w) m0 (fun _ => rfl) hθ
  have two : ‖(2 : PadicAlgCl p)‖ = 1 := by
    rw [← map_ofNat (ε.comp R.subtype) 2]
    exact (un (x := 2)).1 ((map_ofNat ρ 2).trans_ne t')
  have ne (a) : ∃ b : w529675 (Fin g) 4, ε (ϑ (a + w837989 b)) ≠ 0 := by
    obtain ⟨b, o⟩ := Function.ne_iff.1 (X.w457948.sg.w937067 (m := 4) (by decide) four_ne_zero (v382633 ((4 : ℚ)⁻¹ • a)))
    rw [w173335.w038077 X.w457948, w972854, show 4 • (4 : ℚ)⁻¹ • a = a by module, hθ] at o
    exact ⟨b, fun z => o (by simp [(map_eq_zero ε).1 z])⟩
  have s' := w308992 k t' s fun a => by
    obtain ⟨b, o⟩ := w742244 k' two (w295732 h) (fun a => (hR _).1 (ϑ a).2)
      (fun a d => (s a d).imp fun b o => ⟨o.1, un.1 o.2⟩) ne a
    exact ⟨b, un.2 o⟩
  refine ⟨F, _, inferInstance, _, _, k, s', fun m hm => ?_, fun τ q q₀ f fx a a' u => ?_⟩
  · have m0 : m ≠ 0 := by
      rintro rfl
      simp at hm
    have : NeZero (m : F) := ⟨hm⟩
    have p1 : IsPrimitiveRoot (w (2 / m)) m := by
      refine IsPrimitiveRoot.of_map_of_injective (f := e.comp R.subtype) ?_ (e.injective.comp Subtype.val_injective)
      convert Complex.isPrimitiveRoot_exp m m0 using 1
      change e (E _) = _
      rw [X.w457948.ex, w242173.K.ex]
      congr 1
      push_cast
      ring
    rw [← isRoot_cyclotomic_iff, ← map_cyclotomic m ρ]
    exact (p1.isRoot_cyclotomic (Nat.pos_of_ne_zero m0)).map
  obtain ⟨x, v, v'⟩ : ∃ x : w811617 (Fin g) → w529675 (Fin g) 4 → R,
      (∀ a b, w972854 4 (fun s => ρ (w s)) (fun a => ρ (ϑ a)) a b = ρ (x a b)) ∧ ∀ a b, w972854 4 E X.θ a b = m * x a b :=
    ⟨fun a b => w (w419095 (w837989 b) (4 • a)) * ϑ (4 • a + w837989 b), fun a b => (map_mul ρ _ _).symm, fun a b => by
      rw [w972854, hθ, mul_left_comm, MulMemClass.coe_mul]⟩
  obtain ⟨y, hy⟩ := w664428.w098012 X fx u
  simp only [v]
  refine (w388169 hR hρ q₀ f (κ := y * m / τ.1 m) (fun b => ?_) (by simpa only [v] using w020192 k s' a)
    (by simpa only [v] using w020192 k s' a')).imp fun _ => And.right
  have := hy b
  rw [v', v', map_mul] at this
  rw [div_mul_eq_mul_div, eq_div_iff ((_root_.map_ne_zero τ.1).2 m0), mul_comm, this, mul_assoc]

variable {L : w870640} [NumberField L] {e : w340002 →+* ℂ} {E : ℚ → w340002} {g p : ℕ} (X : Ab L e E (Fin g)) [Fact p.Prime]
  {ε : w340002 →+* PadicAlgCl p} (t : p ≠ 2) {r : ℕ} (r₀ : r ≠ 0) (w763354 : 8 ∣ r)
include t r₀ w763354

theorem w462288 (u : w161820 ε fun b : w529675 (Fin g) r => X.θ (w837989 b)) {τ} (f : w963085 ε 1 τ.1)
    (fx : w073952 X.Φ τ 32) {N} (n : ¬ p ∣ N) : w073952 X.Φ τ N := fun y o => by
  obtain ⟨F, _, _, E, θ, h, s, prim, k⟩ := w826864 X t r₀ w763354 u
  obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective y
  obtain ⟨a', e⟩ := QuotientAddGroup.mk_surjective (X.Φ τ a)
  obtain ⟨c, w⟩ := k τ 1 one_ne_zero f fx a a' e.symm
  exact e.symm.trans (w997872.inj h (w191815 t) s prim (mt (CharP.cast_eq_zero_iff F p N).1 n) (by
    rw [e, smul_sub, ← map_nsmul, o, map_zero, sub_zero]) (funext fun b => (pow_one _).symm.trans (w b))).symm

theorem w444672 (u : ∀ τ : v419327 L, w963085 ε 1 τ.1 → ∀ j, w073952 X.Φ τ (2 ^ j)) :
    w161820 ε fun b : w529675 (Fin g) r => X.θ (w837989 b) := fun c => by
  obtain ⟨a, -, z, m⟩ := w274670 X.w691979 X.w457948 (fun d => t ((Nat.prime_dvd_prime_iff_eq Fact.out Nat.prime_two).1 d)) ε u
  obtain ⟨b, hb, q⟩ := (m (w837989 c)).2
  obtain ⟨d, hd⟩ := w938414.w831976 r₀ (c := w837989 c + b) (by
    rw [smul_add]
    exact add_mem (w938414.w454351 r₀ c) (w234642 (.trans (by decide) w763354) hb))
  have := (w869264 X.w457948).w178655.w443008 (w837989 d) _ hd
  rw [add_sub_cancel] at this
  rw [this, map_mul, norm_mul, w295732 (w869264 X.w457948), one_mul] at q
  refine ⟨d, ?_, fun o => z (by simpa [o] using q.symm), fun d' => q ▸ (m _).1⟩
  convert sub_mem (w234642 (by decide : 2 ∣ 4) hb) (nsmul_mem hd 4) using 1
  module

end w595962
