import P.M30886
import P.M92991
import P.M67765

noncomputable section
namespace w439130.w078010.w044297
open w357961 w357961.w560388.w846893 MvPolynomial w439130.w966260.v542217 w439130.w906888
open w439130.V.v748001 (w714333)
open w357961.w080701 (w702044)

structure v999155 (p : ℕ) [Fact p.Prime] (α β κ : Type) [Fintype α] [Fintype β] [Fintype κ] where
  n : ℕ
  N : ℕ
  k : ℕ
  H : ℕ
  len : ℕ
  t : ℕ
  c : ℕ
  k' : ℕ
  den : MvPolynomial α (v608917 p)
  num : β → MvPolynomial α (v608917 p)
  ρ : κ → MvPolynomial α (v608917 p)
  u : ℕ → α
  τ : (α ⊕ β) ⊕ Bool → ℝ
  γ : ℕ → ℝ
  w054410 : 0 < n
  w698356 : c = ((N + n + k + t + 2) * (H + 2) ^ len) ^ 10
  w724485 : c ^ 3 ≤ k'
  w827875 : den.totalDegree ≤ N
  num_le : ∀ l, (num l).totalDegree ≤ N
  w462804 : ∀ i, (ρ i).totalDegree ≤ N
  w270539 : ∀ l, 0 ≤ τ l ∧ τ l ≤ t
  w313984 : w445050 p (w702044 p) n (β := β) den ≠ 0
  T : w007973 (w702044 p) n (α ⊕ β) →ₗ[w702044 p] w007973 (w702044 p) n (α ⊕ β)
  w194135 : ∀ F A, T (pull p (w702044 p) n .inl F * A) = pull p (w702044 p) n .inl F * T A
  T_one : T 1 = w445050 p (w702044 p) n (β := β) den ^ n
  w073507 : ∀ (ω : α ⊕ β → ℝ) (t₀ δ : ℝ) A, 0 ≤ t₀ → (∀ l, 0 ≤ ω l ∧ ω l ≤ t₀) →
      A ∈ w271546 p _ (w702044 p) ω δ →
    T A ∈ w271546 p _ (w702044 p) ω (δ + t₀ * (n * N + N + 1 : ℕ))
  w830762 : ∀ (b : ℕ) A, 1 ≤ b → A ∈ w271546 p _ (w702044 p) 1 b → w138053 p (w702044 p) n den num A →
    w445050 p (w702044 p) n (β := β) den ^ (n * (b - 1)) * T A ∈
      w783971 p (w702044 p) n b (rel p (w702044 p) n den num) * w271546 p _ (w702044 p) 1 (b + n * N * b : ℕ)
  w572395 : w455595 p (w702044 p) n
  w953084 : w439130.V.v748001.w800262
  w630204 : w570292

namespace v999155
variable {p : ℕ} [Fact p.Prime] {α β κ : Type} [Fintype α] [Fintype β] [Fintype κ]
  (D : v999155 p α β κ)

def w691975 : w007973 (w702044 p) D.n α := (w092630 p (w702044 p) (w317477 p _ (w702044 p)) D.den).coeff 0 ^ p ^ (D.n - 1)

abbrev Field : Type := FractionRing (w007973 (w702044 p) D.n α)

def w937253 : w300491 p α D.Field := fun a =>
  WittVector.map (algebraMap (w007973 (w702044 p) D.n α) D.Field) (w317477 p (fun _ : α => D.n) (w702044 p) a)

def w849071 : WittVector p D.Field := Ring.inverse (w092630 p (w702044 p) D.w937253 D.den)

def v779970 : w300491 p (α ⊕ β) D.Field := Sum.elim D.w937253 fun l =>
    D.w849071 * w092630 p (w702044 p) D.w937253 (D.num l)

def w032541 : w007973 (w702044 p) D.n (α ⊕ β) →ₐ[w702044 p] D.Field := ev (w702044 p) _ D.v779970

def v814383 (b : ℝ) : Submodule (w702044 p) D.Field :=
  w714333 p (w702044 p) D.n (fun o : Option α => o.elim D.w849071 D.w937253) b

def v064536 : Submodule (w702044 p) D.Field :=
  w712334 p (w702044 p) D.n D.k fun i => w092630 p (w702044 p) D.w937253 (D.ρ i)

def w779231 (𝒞 : ℕ → Submodule (w702044 p) D.Field) : Prop :=
  𝒞 0 = ⊥ ∧ (∀ a < D.len, 𝒞 (a + 1) ≤ D.v814383 D.k ∧ ∀ q ∈ 𝒞 (a + 1),
    ∃ P R : w007973 (w702044 p) D.n (α ⊕ β), P ∈ w271546 p _ _ (D.τ ∘ .inl) (D.γ a) ∧ P ∈ w271546 p _ _ 1 D.k ∧
        R ∈ w271546 p _ _ 1 D.k ∧
      q ∈ Submodule.span (w702044 p) {D.w032541 P} * D.v814383 D.k ⊔ (𝒞 a ⊔ D.v064536) * D.v814383 D.k ∧
      D.w032541 (P - w397321 p (w702044 p) D.n (D.u a) * R) ∈ (𝒞 a ⊔ D.v064536) * D.v814383 D.k) ∧
  (1 : D.Field) ∈ (𝒞 D.len ⊔ D.v064536) * D.v814383 D.k

def v919740 : w300491 p (Option (β ⊕ κ)) (w007973 (w702044 p) D.n ((α ⊕ β) ⊕ Bool)) := fun i =>
  eval₂ (WittVector.map C) (w317477 p _ (w702044 p)) (w902689 D.den D.num D.ρ i)

def v485645 (j : ℕ) : (α ⊕ β) ⊕ Bool := if j % 3 = 1 then .inl (.inl (D.u (j / 3))) else .inr true

def w986759 (j : ℕ) : ℕ := if j % 3 = 1 then D.H * (D.H + 2) ^ (j / 3) else D.c + 1

def bound (j : ℕ) : ℝ :=
  if j % 3 = 1 then ((D.H + 1) * (D.H + 2) ^ (j / 3) : ℕ) * D.γ (j / 3) +
      (D.t * (D.n * D.N + D.N + 1) : ℕ) else D.c

def w767405 (j : ℕ) : Submodule (w702044 p) (w007973 (w702044 p) D.n ((α ⊕ β) ⊕ Bool)) :=
  w793878 p D.n D.k' (w902689 D.den D.num D.ρ) D.v485645 D.w986759 D.τ D.bound j

def w175660 : Submodule (w702044 p) (w007973 (w702044 p) D.n ((α ⊕ β) ⊕ Bool)) := w783971 p (w702044 p) D.n D.k' D.v919740

def w799342 : w007973 (w702044 p) D.n α →ₐ[w702044 p] w007973 (w702044 p) D.n ((α ⊕ β) ⊕ Bool) :=
  pull p (w702044 p) D.n fun a => .inl (.inl a)

def w091450 : w007973 (w702044 p) D.n (α ⊕ β) →ₐ[w702044 p] w007973 (w702044 p) D.n ((α ⊕ β) ⊕ Bool) :=
  pull p (w702044 p) D.n .inl

def v225305 : ℕ := (D.N + 2) * (D.k + 1)

def w810337 (a : ℕ) : ℕ := D.v225305 * ((D.H + 2) ^ (D.len + 1) - (D.H + 2) ^ (a + 1)) + D.v225305 *
    (D.H + 2) ^ D.len

def w184295 : ℕ := 2 * D.v225305 * (D.H + 2) ^ (2 * D.len)

def w657352 : ℕ := D.n * D.w184295

def w576900 (𝒞 : ℕ → Submodule (w702044 p) D.Field) (a : ℕ) : Prop :=
  ∀ y ∈ (𝒞 a ⊔ D.v064536) ^ ((D.H + 2) ^ a) * D.v814383 (D.w810337 a), ∀ Q : w007973 (w702044 p) D.n α,
    algebraMap _ D.Field Q = algebraMap _ D.Field D.w691975 ^ D.w657352 * y →
    D.w799342 Q ∈ (D.w767405 (3 * a) ⊔ D.w175660) * w271546 p _ (w702044 p) 1 (D.c ^ 2 : ℕ)

end v999155
end w439130.w078010.w044297

end

noncomputable section
namespace w439130.w078010.w044297
open w357961 w357961.w560388.w846893 MvPolynomial w439130.w966260.v542217 w439130.w906888
open w439130.V.v748001 (w714333)
open w357961.w080701 (w702044)

namespace v798222

theorem w735578 (N n k t H len : ℕ) :
    (t + 1) * (4 * (n + 1) * (n * N + 1) *
        (2 * ((N + 2) * (k + 1)) * (H + 2) ^ (2 * len)) + n * N + N + 1) ≤
      ((N + n + k + t + 2) * (H + 2) ^ len) ^ 10 := by
  have hh : 1 ≤ (H + 2) ^ len := Nat.one_le_pow _ _ (by omega)
  rw [mul_comm 2 len, pow_mul]
  generalize (H + 2) ^ len = h at hh ⊢
  obtain ⟨s, hs⟩ : ∃ s, s = N + n + k + t + 2 := ⟨_, rfl⟩
  rw [← hs]
  have h2 : 2 ≤ s := by omega
  have ht : t + 1 ≤ s := by omega
  have hn : n + 1 ≤ s := by omega
  have hnN : n * N + 1 ≤ s ^ 2 := by nlinarith
  have hw : (N + 2) * (k + 1) ≤ s ^ 2 := by nlinarith
  have hB : n * N + N + 1 ≤ s ^ 2 := by nlinarith
  have w004599 : h ^ 2 ≤ h ^ 10 := Nat.pow_le_pow_right hh (by norm_num)
  have w420040 : 1 ≤ h ^ 2 := Nat.one_le_pow _ _ hh
  have w122819 : 9 ≤ s ^ 4 := le_trans (by norm_num) (Nat.pow_le_pow_left h2 4)
  have w696009 : s ^ 2 ≤ s ^ 5 := Nat.pow_le_pow_right (by omega) (by norm_num)
  calc (t + 1) * (4 * (n + 1) * (n * N + 1) * (2 * ((N + 2) * (k + 1)) * h ^ 2) + n * N + N + 1)
      = (t + 1) * (8 * ((n + 1) * (n * N + 1) * ((N + 2) * (k + 1))) * h ^ 2 +
          (n * N + N + 1)) := by ring
    _ ≤ s * (8 * (s * s ^ 2 * s ^ 2) * h ^ 2 + s ^ 2) := by gcongr
    _ ≤ s * (8 * (s * s ^ 2 * s ^ 2) * h ^ 2 + s ^ 5 * h ^ 2) := by
        gcongr
        exact le_trans w696009 (Nat.le_mul_of_pos_right _ w420040)
    _ = 9 * s ^ 6 * h ^ 2 := by ring
    _ ≤ s ^ 4 * s ^ 6 * h ^ 10 := Nat.mul_le_mul (Nat.mul_le_mul_right _ w122819) w004599
    _ = (s * h) ^ 10 := by ring

end v798222

namespace v999155
variable {p : ℕ} [Fact p.Prime] {α β κ : Type} [Fintype α] [Fintype β] [Fintype κ]
  (D : v999155 p α β κ)

theorem w376469 : 4 ≤ D.c := by
  have hh : 1 ≤ (D.H + 2) ^ D.len := Nat.one_le_pow _ _ (by omega)
  have h1 : 2 ≤ (D.N + D.n + D.k + D.t + 2) * (D.H + 2) ^ D.len :=
    le_trans (by omega) (Nat.mul_le_mul (le_refl _) hh)
  rw [D.w698356]
  exact le_trans (by norm_num) (Nat.pow_le_pow_left h1 10)

theorem w336519 : 4 * D.c ^ 2 ≤ D.k' :=
  calc 4 * D.c ^ 2 ≤ D.c * D.c ^ 2 := Nat.mul_le_mul_right _ D.w376469
    _ = D.c ^ 3 := by ring
    _ ≤ D.k' := D.w724485

theorem w853265 :
    (D.t + 1) * (4 * (D.n + 1) * (D.n * D.N + 1) * D.w184295 + D.n * D.N + D.N + 1) ≤ D.c := by
  rw [D.w698356]
  exact v798222.w735578 D.N D.n D.k D.t D.H D.len

theorem w295890 {a : ℕ} (ha : a < D.len) :
    D.w810337 (a + 1) + D.v225305 * ((D.H + 1) * (D.H + 2) ^ (a + 1)) ≤ D.w810337 a := by
  have hle : (D.H + 2) ^ (a + 1 + 1) ≤ (D.H + 2) ^ (D.len + 1) :=
    Nat.pow_le_pow_right (by omega) (by omega)
  have hsplit : (D.H + 2) ^ (a + 1 + 1) =
      (D.H + 2) ^ (a + 1) + (D.H + 1) * (D.H + 2) ^ (a + 1) := by ring
  unfold w810337
  rw [hsplit] at hle ⊢
  generalize (D.H + 1) * (D.H + 2) ^ (a + 1) = R at hle ⊢
  generalize (D.H + 2) ^ (a + 1) = Q at hle ⊢
  generalize (D.H + 2) ^ (D.len + 1) = P at hle ⊢
  generalize D.v225305 * (D.H + 2) ^ D.len = L
  have hPQ : P - (Q + R) + R = P - Q := by omega
  rw [← hPQ, Nat.mul_add]
  omega

theorem w825157 {a : ℕ} (ha : a ≤ D.len) :
    D.w810337 a + (D.H + 2) ^ a * ((D.N + 1) * D.k) ≤ D.w184295 := by
  have hk : (D.N + 1) * D.k ≤ D.v225305 := by unfold v225305; nlinarith
  unfold w810337 w184295
  rcases Nat.eq_zero_or_pos D.len with h0 | hpos
  · obtain rfl : a = 0 := by omega
    simp only [h0, Nat.sub_self, Nat.mul_zero, Nat.zero_add, pow_zero, Nat.mul_one, Nat.one_mul]
    omega
  · have hX : 0 < D.H + 2 := by omega
    have hQ : (D.H + 2) ^ (a + 1) ≤ (D.H + 2) ^ (D.len + 1) := Nat.pow_le_pow_right hX (by omega)
    have hP : (D.H + 2) ^ (D.len + 1) ≤ (D.H + 2) ^ (2 * D.len) :=
        Nat.pow_le_pow_right hX (by omega)
    have hL : (D.H + 2) ^ D.len ≤ (D.H + 2) ^ (2 * D.len) := Nat.pow_le_pow_right hX (by omega)
    have hA : (D.H + 2) ^ a ≤ (D.H + 2) ^ (a + 1) := Nat.pow_le_pow_right hX (by omega)
    calc D.v225305 * ((D.H + 2) ^ (D.len + 1) - (D.H + 2) ^ (a + 1)) + D.v225305 * (D.H + 2) ^ D.len +
          (D.H + 2) ^ a * ((D.N + 1) * D.k)
        ≤ D.v225305 * ((D.H + 2) ^ (D.len + 1) - (D.H + 2) ^ (a + 1)) + D.v225305 * (D.H + 2) ^ D.len +
          D.v225305 * (D.H + 2) ^ (a + 1) := by
          rw [Nat.mul_comm D.v225305 ((D.H + 2) ^ (a + 1))]
          exact Nat.add_le_add_left (Nat.mul_le_mul hA hk) _
      _ = D.v225305 * (D.H + 2) ^ (D.len + 1) + D.v225305 * (D.H + 2) ^ D.len := by
          rw [Nat.add_right_comm, ← Nat.mul_add, Nat.sub_add_cancel hQ]
      _ ≤ D.v225305 * (D.H + 2) ^ (2 * D.len) + D.v225305 * (D.H + 2) ^ (2 * D.len) :=
          Nat.add_le_add (Nat.mul_le_mul_left _ hP) (Nat.mul_le_mul_left _ hL)
      _ = 2 * D.v225305 * (D.H + 2) ^ (2 * D.len) := by ring

theorem w654737 : (D.H + 2) ^ D.len * D.k ≤ D.w810337 D.len := by
  have hk : D.k ≤ D.v225305 := by unfold v225305; nlinarith
  unfold w810337
  rw [Nat.sub_self, Nat.mul_zero, Nat.zero_add, Nat.mul_comm D.v225305]
  exact Nat.mul_le_mul_left _ hk

theorem w810913 {a : ℕ} (ha : a < D.len) : (D.H + 2) ^ (a + 1) * D.v225305 ≤
    D.w184295 := by
  have hle : (D.H + 2) ^ (a + 1) ≤ (D.H + 2) ^ (2 * D.len) :=
      Nat.pow_le_pow_right (by omega) (by omega)
  unfold w184295
  calc (D.H + 2) ^ (a + 1) * D.v225305 ≤ (D.H + 2) ^ (2 * D.len) * D.v225305 :=
        Nat.mul_le_mul_right _ hle
    _ ≤ 2 * ((D.H + 2) ^ (2 * D.len) * D.v225305) := Nat.le_mul_of_pos_left _ (by norm_num)
    _ = 2 * D.v225305 * (D.H + 2) ^ (2 * D.len) := by ring

end v999155
end w439130.w078010.w044297

end

noncomputable section
namespace w439130.w078010.w044297
open w357961 w357961.w560388.w846893 MvPolynomial w439130.w966260.v542217 w439130.w906888
open w439130.V.v748001 (w714333)
open w357961.w080701 (w702044)

namespace v999155
variable {p : ℕ} [Fact p.Prime] {α β κ : Type} [Fintype α] [Fintype β] [Fintype κ]
  (D : v999155 p α β κ)

private theorem w950784 : D.v779970 ∘ Sum.inl = D.w937253 := rfl

private theorem w069045 (F : w007973 (w702044 p) D.n α) :
    ev (w702044 p) (fun _ : α => D.n) D.w937253 F = algebraMap _ D.Field F := by
  have h : ev (w702044 p) (fun _ : α => D.n) D.w937253 =
      IsScalarTower.toAlgHom (w702044 p) (w007973 (w702044 p) D.n α) D.Field := by
    refine MvPolynomial.algHom_ext fun v => ?_
    rw [w695311, IsScalarTower.coe_toAlgHom', w937253, WittVector.map_coeff]
    simp [w317477, v.2]
    rfl
  rw [h, IsScalarTower.coe_toAlgHom']

private theorem w287134 (P : MvPolynomial α (v608917 p)) :
    w092630 p (w702044 p) D.w937253 P =
      WittVector.map (algebraMap (w007973 (w702044 p) D.n α) D.Field)
          (w092630 p (w702044 p) (w317477 p _ (w702044 p)) P) := by
  rw [w092630, w092630, coe_eval₂Hom, coe_eval₂Hom, eval₂_comp_left]
  congr 1

theorem w967646 : pull p (w702044 p) D.n .inl D.w691975 = w445050 p (w702044 p) D.n (β := β) D.den := by
  have h := congrArg (fun w => WittVector.coeff w 0)
      (w439130.V.v801307.w468141.w003238 (p := p) (K := w702044 p) D.n
    (Sum.inl : α → α ⊕ β) id D.den)
  simp only [WittVector.map_coeff, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, id] at h
  rw [w691975, map_pow, w445050, w092630, w092630, coe_eval₂Hom, coe_eval₂Hom,
      MvPolynomial.algebraMap_eq]
  exact congrArg (· ^ p ^ (D.n - 1)) h

theorem w431497 : (w092630 p (w702044 p) (D.v779970 ∘ .inl) D.den).coeff 0 ≠ 0 := by
  rw [w950784, w287134, WittVector.map_coeff]
  refine (map_ne_zero_iff _ (IsFractionRing.injective _ _)).2 fun h0 => D.w313984 ?_
  rw [← w967646, w691975, h0, zero_pow (pow_ne_zero _ (Fact.out : p.Prime).ne_zero), map_zero]

theorem w385654 : w092630 p (w702044 p) D.w937253 D.den * D.w849071 = 1 := by
  have : CharP D.Field p :=
    charP_of_injective_algebraMap (algebraMap (w702044 p) D.Field).injective p
  exact Ring.mul_inverse_cancel _ (WittVector.isUnit_of_coeff_zero_ne_zero _ D.w431497)

theorem w631326 (l : β) :
    w092630 p (w702044 p) (D.v779970 ∘ .inl) D.den * D.v779970 (.inr l) =
        w092630 p (w702044 p) (D.v779970 ∘ .inl) (D.num l) := by
  rw [w950784, show D.v779970 (.inr l) =
      D.w849071 * w092630 p (w702044 p) D.w937253 (D.num l) from rfl,
    ← mul_assoc, w385654, one_mul]

theorem w927745 (F : w007973 (w702044 p) D.n α) : D.w032541 (pull p (w702044 p) D.n .inl F) =
    algebraMap _ D.Field F := by
  rw [w032541, (D.w572395 Sum.inl Sum.inl_injective).2.2.1, w950784, w069045]

theorem w210468 : Function.Injective (ev (w702044 p) (fun _ : α => D.n) (D.v779970 ∘ .inl)) := by
  intro F G h
  rw [w950784, w069045, w069045] at h
  exact IsFractionRing.injective _ _ h

theorem w452702 (h : w348885 p D.n D.den D.num D.ρ D.u (D.τ ∘ .inl) D.γ D.k D.len) :
    ∃ 𝒞 : ℕ → Submodule (w702044 p) D.Field, D.w779231 𝒞 := by
  obtain ⟨𝒞, h𝒞⟩ := h D.Field D.v779970 D.w849071 D.w385654 fun _ => rfl
  exact ⟨𝒞, h𝒞⟩

end v999155
end w439130.w078010.w044297

end

noncomputable section
namespace w439130.w078010.w044297
open w357961 w357961.w560388.w846893 MvPolynomial w439130.w966260.v542217 w439130.w906888
open w439130.V.v748001 (w714333)
open w357961.w080701 (w702044)

namespace v999155
variable {p : ℕ} [Fact p.Prime] {α β κ : Type} [Fintype α] [Fintype β] [Fintype κ]
  (D : v999155 p α β κ)

private theorem w561226 (F : w007973 (w702044 p) D.n α) : D.w091450 (pull p (w702044 p) D.n .inl F) =
    D.w799342 F := by
  have h1 : pull p (w702044 p) D.n (Sum.inl : α → α ⊕ β) F =
      ev (w702044 p) _ (fun s => w317477 p (fun _ : α ⊕ β => D.n) (w702044 p) (Sum.inl s)) F := rfl
  rw [w091450, w799342, h1, w439130.w966260.w279396.w084816]
  simp only [w439130.V.v801307.w468141.w634049]
  rfl

private theorem w341184 (l : β) :
    WittVector.map (pull p (w702044 p) D.n (Sum.inl : α ⊕ β → (α ⊕ β) ⊕ Bool)).toRingHom
      (rel p (w702044 p) D.n D.den D.num l) = D.v919740 (some (.inl l)) := by
  simp only [rel, v919740, w902689, w092630, MvPolynomial.algebraMap_eq, coe_eval₂Hom, map_sub,
      map_mul,
    w439130.V.v801307.w468141.w003238,
        w439130.V.v801307.w468141.w634049, eval₂_sub,
    eval₂_mul, eval₂_rename, eval₂_X, Function.comp_def]

theorem transfer {b e : ℕ} (hb : 1 ≤ b) (w051119 : 2 * b ≤ D.k') (he : e * D.N ≤ b)
    {A : w007973 (w702044 p) D.n (α ⊕ β)}
    {Q : w007973 (w702044 p) D.n α} (hA : A ∈ w271546 p _ (w702044 p) 1 b) (hQ : Q ∈ w271546 p _ (w702044 p) 1 b)
    (h : algebraMap _ D.Field D.w691975 ^ e * D.w032541 A = algebraMap _ D.Field Q) :
    D.w799342 D.w691975 ^ (e + D.n * (2 * b - 1)) * D.w091450 (D.T A) -
      D.w799342 D.w691975 ^ (D.n * (2 * b)) * D.w799342 Q ∈
        D.w175660 * w271546 p _ (w702044 p) 1 (2 * b + D.n * D.N * (2 * b) : ℕ) := by
  obtain ⟨w187344, hpd⟩ : ∃ w187344, pull p (w702044 p) D.n (Sum.inl : α → α ⊕ β) D.w691975 = w187344 := ⟨_, rfl⟩
  have w600512 : w445050 p (w702044 p) D.n (β := β) D.den = w187344 := D.w967646.symm.trans hpd
  obtain ⟨A', hA'⟩ : ∃ A', A' = w187344 ^ e * A - pull p (w702044 p) D.n (Sum.inl : α → α ⊕ β) Q := ⟨_, rfl⟩
  have w247319 : ev (w702044 p) _ D.v779970 A' = 0 := by
    change D.w032541 A' = 0
    rw [hA', map_sub, map_mul, map_pow, ← hpd, D.w927745, D.w927745, h, sub_self]
  have w307406 : w138053 p (w702044 p) D.n D.den D.num A' :=
    D.w630204 p (w702044 p) α β D.Field D.n D.den D.num D.v779970 A' D.w054410 D.w210468
        D.w431497
      D.w631326 w247319
  have w828552 := D.w572395 (Sum.inl : α → α ⊕ β) Sum.inl_injective
  have w387424 : pull p (w702044 p) D.n (Sum.inl : α → α ⊕ β) Q ∈ w271546 p _ (w702044 p) 1 b :=
    w828552.1 1 b Q (by rw [Pi.one_comp]; exact hQ)
  have w462571 : w187344 ^ e ∈ w271546 p _ (w702044 p) 1 (e * D.N : ℕ) := by
    have := w539713 (w439130.V.v801307.w338814.w974630 (β := β) D.w054410 D.w827875) e
    rw [w600512] at this
    simpa [Nat.cast_mul] using this
  have w064461 : A' ∈ w271546 p _ (w702044 p) 1 ((2 * b : ℕ) : ℝ) := by
    have hb' : (e : ℝ) * D.N ≤ b := by exact_mod_cast he
    rw [hA']
    refine sub_mem (w439130.V.v801307.w338814.w282860 (w294710 w462571 hA) ?_)
      (w439130.V.v801307.w338814.w282860 w387424 ?_)
    · push_cast; linarith
    · push_cast; linarith [(Nat.cast_nonneg b : (0 : ℝ) ≤ b)]
  have hT := D.w830762 (2 * b) A' (by omega) w064461 w307406
  rw [w600512] at hT
  have w632569 : D.T A' = w187344 ^ e * D.T A - pull p (w702044 p) D.n (Sum.inl : α → α ⊕ β) Q * w187344 ^ D.n := by
    have w146387 : D.T (pull p (w702044 p) D.n (Sum.inl : α → α ⊕ β) Q) =
        pull p (w702044 p) D.n (Sum.inl : α → α ⊕ β) Q * w187344 ^ D.n := by
      rw [← mul_one (pull p (w702044 p) D.n (Sum.inl : α → α ⊕ β) Q), D.w194135, D.T_one, mul_one, w600512]
    rw [hA', map_sub, w146387, ← hpd, ← map_pow, D.w194135]
  have w036682 : w187344 ^ (e + D.n * (2 * b - 1)) * D.T A - w187344 ^ (D.n * (2 * b)) * pull p (w702044 p) D.n
      (Sum.inl : α → α ⊕ β) Q =
      w187344 ^ (D.n * (2 * b - 1)) * D.T A' := by
    have h2 : D.n * (2 * b) = D.n * (2 * b - 1) + D.n := by
      rw [← Nat.mul_succ]; congr 1; omega
    rw [w632569, h2]
    ring
  have w532567 : (w783971 p (w702044 p) D.n (2 * b) (rel p (w702044 p) D.n D.den D.num)).map
      D.w091450.toLinearMap ≤ D.w175660 :=
    ((D.w572395 (Sum.inl : α ⊕ β → (α ⊕ β) ⊕ Bool) Sum.inl_injective).2.2.2.2
        (some ∘ Sum.inl) _ D.v919740 (2 * b)
      ((Option.some_injective _).comp Sum.inl_injective) fun l j _ => by
        rw [Function.comp_apply, ← D.w341184 l]).trans (w439130.w966260.w249689.w304678 w051119 _)
  have w795580 : ∀ c : ℝ, (w271546 p _ (w702044 p) 1 c).map D.w091450.toLinearMap ≤ w271546 p _ (w702044 p) 1 c := by
    rintro c _ ⟨B, hB, rfl⟩
    exact (D.w572395 (Sum.inl : α ⊕ β → (α ⊕ β) ⊕ Bool) Sum.inl_injective).1 1 c B
        (by rw [Pi.one_comp]; exact hB)
  have h1 := Submodule.mem_map_of_mem (f := D.w091450.toLinearMap) hT
  rw [Submodule.map_mul] at h1
  rw [← w036682] at h1
  have h2 := mul_le_mul' w532567 (w795580 _) h1
  rw [AlgHom.toLinearMap_apply, map_sub, map_mul, map_mul, map_pow, map_pow, ← hpd, D.w561226,
    D.w561226] at h2
  exact h2

end v999155
end w439130.w078010.w044297

end
