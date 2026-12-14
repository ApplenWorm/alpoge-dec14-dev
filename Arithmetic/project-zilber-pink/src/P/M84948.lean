import P.M88254
import P.M00373

set_option autoImplicit false
namespace w581521.w030224
open w581521.w397618 w581521.w397618.w534253 w581521.v169275 w581521.w243304
variable {T : w534253} {m : T.w558391} {V : ValuationSubring ℂ} {A A' : Subgroup T.G} {x y z : T.X} {g : T.G}

theorem w125699 (h : m.w217210 V A x y) : m.w217210 V A y x := ⟨h.2.1, h.1, fun f a => (Valuation.map_sub_swap _ _ _).trans_lt (h.2.2 f a)⟩
theorem w917721 (h : m.w217210 V A x y) (k : m.w217210 V A y z) : m.w217210 V A x z := ⟨h.1, k.2.1, fun f a =>
  sub_add_sub_cancel (T.ev x f) (T.ev y f) _ ▸ Valuation.map_add_lt _ (h.2.2 f a) (k.2.2 f a)⟩
theorem w060802 {f : T.R} (a : g ∈ A) (b : f ∈ T.v062926 A) : T.ev (g • x) f = T.ev x f := by rw [← T.w231077 g f x, b g a]
theorem w458237 (l : g ∈ m.Γ) (a : g ∈ A) (h : m.w217210 V A x y) : m.w217210 V A (g • x) y := ⟨h.1.smul l, h.2.1, fun f b => by
  rw [w060802 a (m.w708764.1 b).1]; exact h.2.2 f b⟩
theorem w794623 (i : m.v463352 V m g) (l : ∀ a ∈ A', g * a * g⁻¹ ∈ A) (h : m.w217210 V A' x y) : m.w217210 V A (g • x) (g • y) :=
  ⟨(i.2 x).2 h.1, (i.2 y).2 h.2.1, fun f b => by
    rw [← inv_inv g, ← w001073, ← w001073]
    refine h.2.2 _ (m.w708764.2 ⟨fun a c => ?_, (m.w708764.1 ((i.1 _).1 ((v074746 g f).symm ▸ m.w708764.2
      ⟨fun a c => (m.w708764.1 b).1 a (bot_le (a := A) c), (m.w708764.1 b).2⟩))).2⟩)
    rw [← w735624, show a * g⁻¹ = g⁻¹ * (g * a * g⁻¹) by group, w735624, (m.w708764.1 b).1 _ (l a c)]⟩
theorem w949402 (h : m.v542217 w340002 x) (g : T.G) : m.v542217 w340002 (g • x) := fun i => by
  rw [← inv_inv g, ← w001073]; exact mem_algebraicClosure_iff.2 (w558391.w873009 h _)
theorem w081481 {s : ℂˣ} (h : s • g • x = x) (η : T.G) : s • g • η • x = (g * η * g⁻¹) • x := by
  conv_rhs => rw [← h, T.w067924, ← mul_smul, inv_mul_cancel_right, mul_smul]

theorem den (w281695 : w724498) (wd : w260169) : w277387 := by
  intro T m m' V p κ κ' _ _ r r' g1 g2 r1 r2 cp x s δ Φ φ Δ 𝒦 𝒥 w357546 w022064 w374330 gp w899098 lv
  have le : m.Γ ≤ Δ := gp.inf.ge.trans inf_le_left
  have le' : m.Γ ≤ 𝒦 := gp.inf.ge.trans inf_le_right
  obtain ⟨w464246, w962180⟩ := gp.w831843
  refine (w281695 T m m' V p κ κ' r r' g1 g2 r1 r2 x s δ Φ φ Δ w357546 w022064 w374330 le fun i η a =>
    ⟨((gp.w059429 i η a).1 0).imp fun _ b => ⟨b.1.1, b.2⟩, (gp.w059429 i η a).2⟩).resolve_right fun ⟨i, N, n0, h⟩ => ?_
  obtain ⟨η, a, b⟩ := gp.w641148 i N n0
  choose! c c1 c2 using fun η a => (gp.w059429 i η a).1 0
  obtain ⟨e, e0, e1⟩ : ∃ e : ℕ → T.G, e 0 = η ∧ ∀ k, e (k + 1) = δ i * (c (e k) * e k) * (δ i)⁻¹ :=
    ⟨fun k => (fun η => δ i * (c η * η) * (δ i)⁻¹)^[k] η, rfl, fun k => Function.iterate_succ_apply' _ k η⟩
  have e2 : ∀ k, e k ∈ Δ ∧ e k * δ i ^ k * η⁻¹ ∈ 𝒦 := fun k => by
    induction k with
    | zero => exact ⟨e0 ▸ a, by simp [e0]⟩
    | succ k ih => exact ⟨e1 k ▸ c2 _ ih.1, by
        rw [e1, show δ i * (c (e k) * e k) * (δ i)⁻¹ * δ i ^ (k + 1) * η⁻¹ = δ i * c (e k) * (e k * δ i ^ k * η⁻¹) by rw [pow_succ']; group]
        exact mul_mem (mul_mem (gp.mem i) (le' (c1 _ ih.1).1)) ih.2⟩
  have h := h e (fun k => c (e k)) fun k => ⟨(e2 k).1, (c1 _ (e2 k).1).1, e1 k⟩
  obtain ⟨a', b'⟩ := e2 N
  rw [e0] at h
  generalize e N = η' at h a' b'
  obtain ⟨j₁, s1⟩ := gp.w519805 _ (inv_mem a') 0
  obtain ⟨j₂, s2⟩ := gp.w519805 _ a j₁
  obtain ⟨M, m0, w624511⟩ := gp.fin j₂
  obtain ⟨j₃, w886459⟩ := gp.int _ a _ (inv_mem a') M m0
  obtain ⟨j₄, w407511⟩ := gp.w519805 _ (inv_mem a') (max j₃ j₂)
  obtain ⟨K, π, w, -, w113447⟩ := g1.2
  obtain ⟨γ, t1, t2⟩ := w113447.w686654 ⟨(lv j₄).1.1, (lv j₄).1.2.1, (lv j₄).1.2.2⟩ (w125699 h)
  have w823203 := w794623 (A := m.Γ ⊓ 𝒥 (max j₃ j₂)) (A' := m.Γ ⊓ 𝒥 j₄) (w374330 _ (inv_mem a')).1 (fun d q => ⟨gp.inf.le
    ⟨Δ.mul_mem (Δ.mul_mem (inv_mem a') (le q.1)) (inv_mem (inv_mem a')), (w962180 _).1 (w407511 d q.2)⟩, w407511 d q.2⟩) t2
  rw [inv_smul_smul, ← mul_smul, ← mul_smul] at w823203
  have w748634 := Δ.mul_mem (Δ.mul_mem (inv_mem a') (le t1)) a
  obtain ⟨σ, hσ⟩ : ∃ σ, σ = η'⁻¹ * γ * η := ⟨_, rfl⟩
  rw [← hσ] at w823203 w748634
  obtain ⟨l1, w079641⟩ := lv (max j₃ j₂)
  obtain ⟨n1, w570428⟩ := w962180 (max j₃ j₂)
  have fr := fun g y (a : g ∈ m.Γ) c => (w113447.v456095 (x := y) g1.1 l1.1 l1.2.1 w079641 a c).2
  have u : η * ((δ i ^ N)⁻¹ * σ) * η⁻¹ ∈ 𝒦 := by
    rw [show η * ((δ i ^ N)⁻¹ * σ) * η⁻¹ = (η' * δ i ^ N * η⁻¹)⁻¹ * γ by rw [hσ]; group]
    exact mul_mem (inv_mem b') (le' t1)
  have := w886459 γ t1 σ hσ (fun i => w464246 (le_max_left j₃ j₂) ?_) i N u
  · refine b ?_
    rw [show η * δ i ^ N * η⁻¹ = η * σ * η⁻¹ * (η * ((δ i ^ N)⁻¹ * σ) * η⁻¹)⁻¹ by group]
    exact mul_mem ((w962180 _).1 (s2 _ (w464246 (le_max_right j₃ j₂) (fr _ _ (gp.inf.le ⟨w748634, this⟩) w823203)))) (inv_mem u)
  have k : ∀ n : ℕ, ∃ τ ∈ Δ, m.w217210 V (m.Γ ⊓ 𝒥 (max j₃ j₂)) (τ • x) x ∧ τ * (δ i ^ n * σ * (δ i ^ n)⁻¹)⁻¹ ∈ 𝒥 (max j₃ j₂) := fun n => by
    induction n with
    | zero => exact ⟨σ, w748634, w823203, by simp⟩
    | succ n ih =>
      obtain ⟨τ, v1, v2, v3⟩ := ih
      obtain ⟨d, d1, d2⟩ := (gp.w059429 i τ v1).1 (max j₃ j₂)
      have f := (w357546.fix.2 i).1
      have := wd T m m' V p κ κ' r r' g1 g2 r1 r2 cp _ _ _ _ _ ((d * τ) • x) x (w357546.pf i) (w899098 i) l1 w079641
        (fun a q o => ⟨o, w570428 _ (gp.mem i) a q.2⟩) (w949402 w022064 _) w022064 (mul_smul d τ x ▸ w458237 d1.1 d1 v2)
        (w081481 f _ ▸ ((w374330 _ d2).1.2 x).2 w357546.fix.1) (f.symm ▸ w357546.fix.1)
      rw [w081481 f, f] at this
      refine ⟨_, d2, this, ?_⟩
      rw [show δ i * (d * τ) * (δ i)⁻¹ * (δ i ^ (n + 1) * σ * (δ i ^ (n + 1))⁻¹)⁻¹ =
        δ i * (d * (τ * (δ i ^ n * σ * (δ i ^ n)⁻¹)⁻¹)) * (δ i)⁻¹ by rw [pow_succ']; group]
      exact w570428 _ (gp.mem i) _ (mul_mem d1.2 v3)
  obtain ⟨τ, v1, v2, v3⟩ := k M
  have := fr (τ * σ⁻¹) (σ • x) (gp.inf.le ⟨Δ.mul_mem v1 (inv_mem w748634), by
    rw [show τ * σ⁻¹ = τ * (δ i ^ M * σ * (δ i ^ M)⁻¹)⁻¹ * δ i ^ M * (η'⁻¹ * (γ * (η * (δ i ^ M)⁻¹ * η⁻¹) * γ⁻¹) * η'⁻¹⁻¹) by
      rw [hσ]; group]
    exact 𝒦.mul_mem (𝒦.mul_mem (n1 v3) (pow_mem (gp.mem i) M)) ((w962180 0).1 (s1 _ ((w962180 _).2 _ (le' t1) _ (s2 _ (inv_mem (w624511 i))))))⟩)
    (by rw [← mul_smul, inv_mul_cancel_right]; exact w917721 v2 (w125699 w823203))
  rw [show δ i ^ M * σ * (δ i ^ M)⁻¹ * σ⁻¹ = (τ * (δ i ^ M * σ * (δ i ^ M)⁻¹)⁻¹)⁻¹ * (τ * σ⁻¹) by group]
  exact mul_mem (inv_mem v3) this

end w581521.w030224
