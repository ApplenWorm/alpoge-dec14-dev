import P.M68777

set_option autoImplicit false
noncomputable section
namespace w581521.w608183.w123324
open Matrix L
open w692049 (w962158)
open W (w039537)
theorem w163699 {n : ℕ} {K : Type} [Field K] {a b k : GL (Fin n) K} : k ∈ v888293 {a.1, b.1} ↔ a * k = k * a ∧ b * k = k * b :=
  ⟨fun h => have := ((Submonoid.mem_units_iff _ _).1 h).1
    ⟨Units.ext (this _ (.inl rfl)), Units.ext (this _ (.inr rfl))⟩, fun h =>
    have : ∀ z ∈ ({a.1, b.1} : Set _), z * k.1 = k.1 * z := by
      rintro _ (rfl | rfl); exacts [congrArg Units.val h.1, congrArg Units.val h.2]
    (Submonoid.mem_units_iff _ _).2 ⟨this, fun z c => Commute.units_inv_right (this z c)⟩⟩
theorem w428759 {n N : ℕ} {a a' : w476069 n} (h : w962158 N a.1) (e : ∀ l : w682678, ∃ κ, w488775 (w972854 l) 1 κ ∧ w733344 l a' = κ⁻¹ * w733344 l a * κ) : w962158 N a'.1 :=
  (w039603 h.1).1 fun l => by
    obtain ⟨κ, p, q⟩ := e l
    simpa [q] using w267958 (w267958 (w974903 p) ((w039603 h.1).2 h l) one_pos.le (by positivity)) p (by positivity) one_pos.le
theorem w091712 (w012699 : w307487) (w628094 : w394847) : w790667 := fun n => by
  classical
  obtain ⟨c, h0⟩ := w012699 n
  refine ⟨c, fun D k r z Δ N M δ w g hn em d1 x hx w080424 => ?_⟩
  have m := g.pos.2.1
  have n1 : ∀ l ∉ g.T, ‖(M : ℚ_[l.1])‖ = 1 := fun l h =>
    Padic.norm_natCast_eq_one_iff.2 (l.2.coprime_iff_not_dvd.2 (mt (g.pos.2.2.2 l).2 h))
  choose 𝒱 v1 v2 v3 using fun l => (g.lo l).w085426
  obtain ⟨j, U, y, d, a1, a2, a3⟩ := h0 D k r z Δ N M (∏ l ∈ g.T, g.I l) g.Γ (fun e => {a | a ∈ Q D ∧ e.1 ≠ 1 ∧
    (∀ a ∈ [e.1, e.2], a ∈ Q D ∧ w962158 N a.1) ∧ (∀ l ∉ g.T, w733344 l.1 a ∈ w990568 D M l) ∧ ∀ l : g.T, ∃ κ ∈ w513889 D.L l.1,
      w733344 l.1 e.1 = κ⁻¹ * w733344 l.1 δ * κ ∧ w733344 l.1 e.2 = κ⁻¹ * w733344 l.1 w * κ ∧ ↑(κ * w733344 l.1 a) ∈ 𝒱 l}) hn em (w441847 g) fun e =>
    ⟨fun a ⟨w747348, w583709, w462446, w810668, w623347⟩ => ⟨w747348, w583709, w462446, fun γ hγ => by
      obtain ⟨g1, g2⟩ := (w257436 three_pos dvd_rfl).1 hγ
      have t : ∀ a ∈ [e.1, e.2], γ * a * γ⁻¹ ∈ Q D ∧ w962158 N (γ * a * γ⁻¹).1 := fun a p => ⟨mul_mem (mul_mem g1 (w462446 a p).1) (inv_mem g1),
        w428759 (w462446 a p).2 fun l => ⟨_, w974903 (w824847 (g2 l)), by rw [map_mul, map_mul, map_inv, inv_inv]⟩⟩
      refine ⟨mul_mem g1 w747348, fun o => w583709 (by simpa using o), List.forall_mem_cons.2 ⟨t _ (by simp), List.forall_mem_singleton.2
        (t _ (by simp))⟩, fun l p => ?_, fun l => ?_⟩
      · rw [map_mul]
        exact mul_mem (w530722 (norm_nonneg _) ((w539718 3).trans (n1 l p).ge) (w539718 M) (g2 l)) (w810668 l p)
      · obtain ⟨κ, w456038, w475049, w303567, w824431⟩ := w623347 l
        refine ⟨_, mul_mem w456038 (inv_mem (g2 l)), ?_, ?_, by rwa [map_mul, mul_assoc, inv_mul_cancel_left]⟩ <;>
          simp only [map_mul, map_inv, w475049, w303567] <;> group⟩, by
      generalize_proofs
      set S : Set (w476069 D.n) := {a | _} with hS
      obtain o | ⟨a₀, p₀⟩ := S.eq_empty_or_nonempty
      · exact ⟨∅, Nat.zero_le _, fun a p => absurd (o ▸ p) (Set.notMem_empty a)⟩
      choose κ w456038 w475049 w303567 _ using p₀.2.2.2.2
      have t : ∀ a : S, ∀ l : g.T, ↑(κ l * w733344 l.1 a.1) ∈ 𝒱 l := fun a l => by
        obtain ⟨κ', u1, w780697, w991243, u4⟩ := a.2.2.2.2.2 l
        have t : ∀ s : w872068 D.n l.1, (κ l)⁻¹ * s * κ l = κ'⁻¹ * s * κ' → s * (κ l * κ'⁻¹) = κ l * κ'⁻¹ * s := fun s p =>
          calc _ = κ l * ((κ l)⁻¹ * s * κ l) * κ'⁻¹ := by group
            _ = _ := by rw [p]; group
        have := v2 l (κ l * κ'⁻¹) ⟨(w513889 _ _).mul_mem (w456038 l) (inv_mem u1), w163699.2 ⟨t _ ((w475049 l).symm.trans w780697), t _ ((w303567 l).symm.trans w991243)⟩⟩ _ u4
        rwa [MulAction.Quotient.smul_mk, smul_eq_mul, mul_assoc, inv_mul_cancel_left] at this
      obtain ⟨R, -, r2, w080042⟩ := v302180 Set.univ fun (a : S) (l : g.T) => (⟨_, t a l⟩ : 𝒱 l)
      refine ⟨R.image (↑), Finset.card_image_le.trans (r2.trans ?_), fun a p => ?_⟩
      · rw [Fintype.card_pi, ← g.T.prod_coe_sort]
        exact Finset.prod_le_prod fun l _ => (Fintype.card_coe _).trans_le (v1 l)
      obtain ⟨b, u, v⟩ := w080042 ⟨a, p⟩ trivial
      refine ⟨b, Finset.mem_image_of_mem _ u, (w951674 g).2 ⟨mul_mem (inv_mem b.2.1) p.1, fun l => ?_⟩⟩
      rw [map_mul, map_inv]
      by_cases o : l ∈ g.T
      · have := QuotientGroup.eq.1 (congrArg Subtype.val (congrFun v ⟨l, o⟩))
        rwa [_root_.mul_inv_rev, mul_assoc, inv_mul_cancel_left] at this
      · exact w870976 g l (mul_mem (inv_mem (b.2.2.2.2.1 l o)) (p.2.2.2.1 l o))⟩
  refine ⟨j, U, y, d, a1, a2, ?_⟩
  rintro _ ⟨q, hq, rfl⟩
  choose s s1 s2 using hq.2
  choose ζ w617143 w020316 u u1 w780697 using fun l => v3 l _ (s1 l)
  obtain ⟨p, p1, p2⟩ := w628094 D g.pos.1 g.T (fun l => if l ∈ g.T then u l else 1) (M * M ^ 2) (by positivity)
    (fun l h => by rw [ite_eq_left h]; exact u1 l) fun l h => ite_eq_right h
  have w810407 := (w039603 m).2 (w195107 g hq)
  have t := fun l => w823042 m (w645347 hq.1 _) (w810407 l) (p2 l)
  have t0 : ∀ l ∉ g.T, w733344 l.1 (q⁻¹ * (p * q)) ∈ w990568 D M l := fun l h => by
    convert t l using 1
    rw [ite_eq_right h, map_mul, map_mul, map_inv]; group
  have t1 : ∀ l ∈ g.T, (ζ l)⁻¹ * w733344 l.1 (p * q) ∈ w513889 D.L l := fun l h => by
    convert mul_mem (w780697 l) ((g.lo l).w499190.1 (mul_mem (s2 l) (w870976 g l (t l)))) using 1
    rw [ite_eq_left h, map_mul]; group
  have r1 := mul_mem p1 hq.1
  generalize p * q = ρ at t0 t1 r1
  have w391106 : ∀ (l : w682678) a, w733344 l a * ζ l = ζ l * w733344 l a →
      w733344 l (ρ⁻¹ * a * ρ) = ((ζ l)⁻¹ * w733344 l ρ)⁻¹ * w733344 l a * ((ζ l)⁻¹ * w733344 l ρ) := fun l a e => by
    rw [map_mul, map_mul, map_inv, _root_.mul_inv_rev, inv_inv, mul_assoc _ (ζ l), ← e]; group
  have t2 : ∀ a ∈ [δ, w], (∀ l : w682678, w733344 l a * ζ l = ζ l * w733344 l a) → (ρ⁻¹ * a * ρ ∈ Q D ∧ w962158 N (ρ⁻¹ * a * ρ).1) ∧
      w039537 (ρ⁻¹ * a * ρ).1 (w039537 ρ⁻¹.1 x) = w039537 ρ⁻¹.1 x := fun a b e => ⟨⟨mul_mem (mul_mem (inv_mem r1) (w080424 a b).1) r1,
    w428759 (w080424 a b).2.1 fun l => if h : l ∈ g.T then ⟨_, w824847 (t1 l h), w391106 l a (e l)⟩ else ⟨w733344 l ρ, by
      simpa [n1 l h] using w267958 (w810407 l) (w824847 (t0 l h)) (by positivity) one_pos.le, by rw [map_mul, map_mul, map_inv]⟩⟩, by
    rw [← w528135, Units.val_mul, Units.mul_inv_cancel_right, Units.val_mul, w528135, (w080424 a b).2.2]⟩
  have e1 := fun l => (w163699.1 (w617143 l).2).1
  have e2 := fun l => (w163699.1 (w617143 l).2).2
  refine a3 _ ⟨(ρ⁻¹ * δ * ρ, ρ⁻¹ * w * ρ), ρ⁻¹ * q, ⟨mul_mem (inv_mem r1) hq.1, fun o => d1 (by simpa [mul_assoc, inv_mul_eq_one] using o),
    List.forall_mem_cons.2 ⟨(t2 _ (by simp) e1).1, List.forall_mem_singleton.2 (t2 _ (by simp) e2).1⟩,
    fun l h => by simpa using inv_mem (t0 l h), fun l => ⟨_, t1 l l.2, w391106 _ _ (e1 l), w391106 _ _ (e2 l), ?_⟩⟩, _, w790924 (inv_mem r1) hx,
    (t2 _ (by simp) e1).2, (t2 _ (by simp) e2).2, by rw [← w528135, ← Units.val_mul]; congr 2; group⟩
  convert w020316 l using 1
  refine (QuotientGroup.eq.2 ?_).symm
  convert s2 l using 1
  rw [map_mul, map_inv]; group
end w581521.w608183.w123324
