import P.M07061
import P.M05971
import P.M19919
import P.M17088
import P.M74023
import P.M81506
import P.M62600

open w217432 v790910 w239205.T w242173.K w123946 w892023 Matrix Module
noncomputable section
namespace w357067.w664428

variable {K M : w870640} {A B C : w589644 K} {e : w340002 →+* ℂ} {ε : ℚ → w340002} {g : ℕ} {X : Ab M e ε (Fin g)}
  {π : w811617 (Fin g) →+ v790910.w207321 A}

theorem w635989 [NumberField K] (Y : Finset w340002) :
    ∃ m, ∀ g : v419327 K, w788031 m g.1 → ∀ z ∈ Y, g.1 z = z := by
  have f := w613759 (N := (w217432.v050344 (Y : Set w340002)).comap (v419327 K).subtype) ⟨Y, fun _ a => a⟩
  let E₀ := fun w : w793557 K => (w153490 w).some
  refine ⟨f.toFinset.sup fun w => (E₀ w).p, fun g ⟨p, hp, e, lt, i⟩ => by_contra fun c => ?_⟩
  let E : v200799 (w711555.v113605 (e.comp (algebraMap K w340002))) := ⟨p, e, fun _ => Iff.rfl⟩
  have a := Finset.le_sup (f := fun w => (E₀ w).p) (f.mem_toFinset.2 ⟨g, ⟨E, i⟩, c⟩)
  have b := ((E₀ _).w093269 _).1 ((E.w093269 p).2 dvd_rfl)
  rw [Int.natCast_dvd_natCast, Nat.prime_dvd_prime_iff_eq (E₀ _).prime.out hp.out] at b
  exact (b ▸ a).not_gt lt

theorem w269095.w373349 (h : w269095 A X π) (σ : v419327 K) (a) : ∃ a', σ • π a = π a' := by
  obtain ⟨n, n0, k⟩ := w585191 h a
  obtain ⟨a', e⟩ := h.w069986 (σ • π a) (isOfFinAddOrder_iff_nsmul_eq_zero.2
    ⟨n, Nat.pos_of_ne_zero n0, by rw [← smul_comm, k, smul_zero]⟩)
  exact ⟨a', e.symm⟩

theorem w269095.v224196 (h : w269095 A X π) {j : ℕ} {P : v790910.w207321 A} (p : 2 ^ j • P = 0) : ∃ a, π a = P :=
  h.w069986 P (isOfFinAddOrder_iff_nsmul_eq_zero.2 ⟨_, by positivity, p⟩)

theorem w269095.w420516 [NumberField K] [NumberField M] (h : w269095 A X π) : ∃ m, ∀ σ : v419327 K, w788031 m σ.1 →
    ∀ (j : ℕ) (P : v790910.w207321 A), 2 ^ j • P = 0 → σ • P = P := by
  obtain ⟨S, hS⟩ := w217432.w207321.w352749 M
  obtain ⟨m₁, h₁⟩ := w635989 (K := K) S
  obtain ⟨m₂, h₂⟩ := X.w691979.w420516
  obtain ⟨n, n0, hn⟩ := h.ker.2
  obtain ⟨k, c, hc, d⟩ := w239205.T.w459602.v804236 (r := 2) n n0
  refine ⟨max m₁ m₂, fun σ i j P p => ?_⟩
  obtain ⟨a, rfl⟩ := h.v224196 p
  let D : v790910.w207321 A →+ v790910.w207321 A := DistribSMul.toAddMonoidHom _ σ - AddMonoidHom.id _
  have hD : ∀ P, D P = σ • P - P := fun _ => rfl
  rw [← sub_eq_zero, ← hD]
  refine w393334 π D hc d (w547089 (by positivity)) (fun j a p => ?_) j a p
  obtain ⟨a', e⟩ := h.w373349 σ a
  obtain ⟨γ, hγ⟩ : ∃ γ : v419327 M, σ.1 = γ.1 :=
    ⟨⟨σ.1, hS _ (h₁ σ (w992048 i (le_max_left ..)))⟩, rfl⟩
  have u := h.w670872 γ σ hγ a a' e
  rw [h₂ γ (hγ ▸ w992048 i (le_max_right ..)) j _ (by
    rw [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff]
    exact h.ker.1 ((map_nsmul π _ _).trans p))] at u
  rw [hD, e, ← map_sub, ← map_nsmul]
  exact hn _ (QuotientAddGroup.eq_iff_sub_mem.1 u.symm)

end w357067.w664428

end
