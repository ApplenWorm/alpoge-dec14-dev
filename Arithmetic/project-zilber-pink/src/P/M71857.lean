import P.M73197
import P.M78705

set_option autoImplicit false
noncomputable section
namespace w175273.J
open Matrix Complex Filter Topology w581521 w581521.N w581521.N.w019269 w581521.w234091.w544874 w892357 w175273.N Metric MvPolynomial
open w810138 (w300491 w478944 w890648)
open w228282 (w228578 w573246)
open w581521.N.w082629 (v749107 w971033)
variable {g r M : ℕ} {B : w892357 g} {α α' β : Type}

def w747348 (T : w300491 (g + g + (r + r))) : w300491 (g + r) := T.submatrix (w573246 g r g r ∘ .inl) (w573246 g r g r ∘ .inl)
def w583709 (T : w300491 (g + g + (r + r))) : w300491 (g + r) := T.submatrix (w573246 g r g r ∘ .inr) (w573246 g r g r ∘ .inr)
theorem w370317 (s T : w300491 (g + r)) : w747348 (w228578 s T) = s := by ext i j; simp [w228578, w747348]
theorem w902355 (s T : w300491 (g + r)) : w583709 (w228578 s T) = T := by ext i j; simp [w228578, w583709]
def w692876 : (w300491 (g + r) × w300491 (g + r)) →ₗ[ℂ] w300491 (g + g + (r + r)) where
  toFun p := w228578 p.1 p.2
  map_add' p q := by
    ext i j
    obtain ⟨i | i, rfl⟩ := (w573246 g r g r).surjective i <;> obtain ⟨j | j, rfl⟩ := (w573246 g r g r).surjective j <;> simp [w228578]
  map_smul' c p := by
    ext i j
    obtain ⟨i | i, rfl⟩ := (w573246 g r g r).surjective i <;> obtain ⟨j | j, rfl⟩ := (w573246 g r g r).surjective j <;> simp [w228578]
open Classical in
def w897044 (θ : w300491 (g + r) → α → ℂ) (T : w300491 (g + g + (r + r))) (o : Option (α × α)) : ℂ :=
  o.elim (if T = w228578 (w747348 T) (w583709 T) then 0 else 1) fun i => θ (w747348 T) i.1 * θ (w583709 T) i.2
theorem w901540 {θ : w300491 (g + r) → α → ℂ} {𝔊 w903369} (h : w229605 θ 𝔊) (h' : w229605 θ w903369) : w229605 (w897044 θ) {T | ∃ s ∈ 𝔊, ∃ p ∈ w903369, T = w228578 s p} := by
  obtain ⟨K, κ, _, Λ, A, c₀, 𝔉, c, F, h, s⟩ := h
  obtain ⟨K', κ', _, Λ', A', w870404, w473497, c', F', h', s'⟩ := h'
  let f : (Fin (K + K') → ℂ) →ₗ[ℂ] _ := LinearMap.funLeft ℂ ℂ (Fin.castAdd K')
  let f' : (Fin (K + K') → ℂ) →ₗ[ℂ] _ := LinearMap.funLeft ℂ ℂ (Fin.natAdd K)
  refine ⟨K + K', κ ⊕ κ', inferInstance, w692876 ∘ₗ (Λ ∘ₗ f).prod (Λ' ∘ₗ f'), w184513 (A ∘ₗ f) (A' ∘ₗ f'), Sum.elim c₀ w870404,
    {ζ | f ζ ∈ 𝔉 ∧ f' ζ ∈ w473497}, max c c', fun q o => o.elim 0 fun i => F (q ∘ Fin.castAdd K') i.1 * F' (q ∘ Fin.natAdd K) i.2,
    ⟨⟨fun ζ z i j => ?_, fun ζ z => Sum.rec (h.int.2 _ fun _ => z _) (h'.int.2 _ fun _ => z _)⟩,
      fun ζ => (IsSymm.fromBlocks (h.w419095 _) transpose_zero (h'.w419095 _)).submatrix _, fun ζ u ζ' v e => ?_, fun ζ m => ?_, fun ζ => ?_,
      fun q m o => o.rec (zero_mem _) fun i => mul_mem (w423796 _ h.w464246 (fun _ m => m.1) q m i.1) (w423796 _ h'.w464246 (fun _ m => m.2) q m i.2)⟩,
    ?_⟩
  · have u := h.int.1 (f ζ) fun _ => z _
    have v := h'.int.1 (f' ζ) fun _ => z _
    change w228578 (Λ (f ζ)) (Λ' (f' ζ)) i j ∈ _
    obtain ⟨i | i, rfl⟩ := (w573246 g r g r).surjective i <;> obtain ⟨j | j, rfl⟩ := (w573246 g r g r).surjective j <;>
      simp only [w228578, reindex_apply, submatrix_apply, Equiv.symm_apply_apply]
    exacts [u i j, zero_mem _, zero_mem _, v i j]
  · obtain ⟨e1, e2⟩ := w857999 e
    exact funext (Fin.addCases (congrFun (h.inj (funext fun k => congrFun u (.inl k)) (funext fun k => congrFun v (.inl k)) e1))
      (congrFun (h'.inj (funext fun k => congrFun u (.inr k)) (funext fun k => congrFun v (.inr k)) e2)))
  · obtain ⟨u1, w780697⟩ := h.box _ m.1
    obtain ⟨v1, v2⟩ := h'.box _ m.2
    exact ⟨funext (Sum.rec (congrFun u1) (congrFun v1)), Fin.addCases (fun j => ⟨(w780697 j).1, (w780697 j).2.trans (le_max_left _ _)⟩)
      fun j => ⟨(v2 j).1, (v2 j).2.trans (le_max_right _ _)⟩⟩
  · obtain ⟨u, u0, u1⟩ := h.par (f ζ)
    obtain ⟨v, v0, v1⟩ := h'.par (f' ζ)
    refine ⟨u * v, mul_ne_zero u0 v0, funext fun o => ?_⟩
    change w897044 θ (w228578 (Λ (f ζ)) (Λ' (f' ζ))) o = _
    rw [w897044, w370317, w902355, if_pos rfl, u1, v1]
    exact o.rec (mul_zero _).symm fun i => mul_mul_mul_comm _ _ _ _
  · rintro _ ⟨p, m, p', m', rfl⟩
    obtain ⟨ζ, z, rfl⟩ := s m
    obtain ⟨ζ', z', rfl⟩ := s' m'
    have e1 : f (Fin.addCases ζ ζ') = ζ := funext fun j => by simp [f]
    have e2 : f' (Fin.addCases ζ ζ') = ζ' := funext fun j => by simp [f']
    exact ⟨Fin.addCases ζ ζ', ⟨e1.symm ▸ z, e2.symm ▸ z'⟩, congrArg₂ w228578 (congrArg Λ e1) (congrArg Λ' e2)⟩
section
variable {D D' E : w063846} {e : Fin D.n ⊕ Fin D'.n ≃ Fin E.n} (q : w234091.w028215 e)
include q
theorem w274741 {a b x y x' y'} (u : w165337 E (w601501 ℂ e (a, b)) (w426023 e x x') (w426023 e y y')) : w165337 D a x y ∧ w165337 D' b x' y' := by
  have v := u.2
  rw [w675887 q, w457470, w457470, w150287, w155990, w150287, w584070] at v
  exact ⟨⟨((w719340 q _ _).1 u.1).1, v.1⟩, ((w719340 q _ _).1 u.1).2, v.2⟩
theorem w458898 (w109143 : N.w781405) {θ : w295602 D.n ℝ → α → ℂ} {θ' : w295602 D'.n ℝ → α' → ℂ} {𝔊 w903369} (h : v821721 θ 𝔊) (h' : v821721 θ' w903369) :
    v821721 (w234091.w228768 e θ θ') {y | ∃ a ∈ 𝔊, ∃ b ∈ w903369, y = w426023 e a b} := by
  obtain ⟨K, κ, _, x₀, G, Z, A, 𝔉, c, F, h, s⟩ := h
  obtain ⟨K', κ', _, x₁, G', Z', A', w473497, c', F', h', s'⟩ := h'
  let f : (Fin (K + K') → ℂ) →ₗ[ℂ] _ := LinearMap.funLeft ℂ ℂ (Fin.castAdd K')
  let f' : (Fin (K + K') → ℂ) →ₗ[ℂ] _ := LinearMap.funLeft ℂ ℂ (Fin.natAdd K)
  obtain ⟨b, w277002, w747348, w583709⟩ : ∃ b : ℝ, 0 ≤ b ∧ c ≤ b ∧ c' ≤ b := ⟨max 0 (max c c'), by simp, by simp, by simp⟩
  have m0 := (w719340 q _ _).2 ⟨h.mem, h'.mem⟩
  have t := fun ζ m ζ' m' => w813169 q (h.box ζ m).2.2.2 (h'.box ζ' m').2.2.2
  have w855738 := fun ζ m ζ' m' => w971033 w109143 m0 (w911411 q (h.aut _) (h'.aut _)) (t ζ m ζ' m')
  refine ⟨K + K', κ ⊕ κ', inferInstance, w426023 e x₀ x₁, fun ζ => w601501 ℂ e (G (f ζ), G' (f' ζ)), w900012 ℂ e ∘ₗ (Z ∘ₗ f).prod (Z' ∘ₗ f'),
    w184513 (A ∘ₗ f) (A' ∘ₗ f'), {ζ | f ζ ∈ 𝔉 ∧ f' ζ ∈ w473497}, b, fun q i => F (q ∘ Fin.castAdd K') i.1 * F' (q ∘ Fin.natAdd K) i.2,
    ⟨m0, ⟨fun ζ z => w527758 (P := (· ∈ (⊥ : Subring ℂ))) (h.int.1 _ fun _ => z _) (h'.int.1 _ fun _ => z _),
      fun ζ z => Sum.rec (h.int.2 _ fun _ => z _) (h'.int.2 _ fun _ => z _)⟩,
      fun _ _ ζ p => w575604 (h.pm _ _ _ fun _ => p _) (h'.pm _ _ _ fun _ => p _), fun ζ => w911411 q (h.aut _) (h'.aut _),
      fun ζ t e => ?_, fun ζ m => ?_, fun p m => ?_, fun q m i => mul_mem (w423796 _ h.w464246 (fun _ m => m.1) q m i.1)
        (w423796 _ h'.w464246 (fun _ m => m.2) q m i.2)⟩, ?_⟩
  · change _ = E.e2 (w426023 _ (Z (f t)) (Z' (f' t))) * _
    rw [w205718 q, ← map_mul, Prod.mk_mul_mk, ← h.add _ _ (funext fun k => congrFun e (.inl k)),
      ← h'.add _ _ (funext fun k => congrFun e (.inr k)), map_add, map_add]
  · obtain ⟨u1, w780697, w991243, -⟩ := h.box _ m.1
    obtain ⟨v1, v2, v3, -⟩ := h'.box _ m.2
    rw [w855738 _ m.1 _ m.2]
    refine ⟨Fin.addCases (fun j => ⟨(u1 j).1, (u1 j).2.trans w747348⟩) fun j => ⟨(v1 j).1, (v1 j).2.trans w583709⟩,
      Sum.rec (fun k => (w780697 k).trans w747348) fun k => (v2 k).trans w583709, ?_, t _ m.1 _ m.2⟩
    change ‖w426023 e (Z (f ζ)) (Z' (f' ζ)) + (2 * I) • v337716 (w426023 e _ _)‖ ≤ b
    rw [w457470, w621325, w416178]
    exact (pi_norm_le_iff_of_nonneg w277002).2 (w527758 (P := (‖·‖ ≤ b)) (fun i => (norm_le_pi_norm _ i).trans (w991243.trans w747348))
      fun i => (norm_le_pi_norm _ i).trans (v3.trans w583709))
  · rw [w855738 _ m.1 _ m.2]
    filter_upwards [f.continuous_of_finiteDimensional.continuousAt.eventually (h.loc _ m.1),
      f'.continuous_of_finiteDimensional.continuousAt.eventually (h'.loc _ m.2)] with ζ u v
    refine ⟨fun w => funext (Fin.addCases (congrFun (u.1 (w274741 q w).1)) (congrFun (v.1 (w274741 q w).2))), fun y w => ?_⟩
    obtain ⟨y, y', rfl⟩ := w133794 e y
    obtain ⟨u, u0, u1⟩ := u.2 _ (w274741 q w).1
    obtain ⟨v, v0, v1⟩ := v.2 _ (w274741 q w).2
    refine ⟨u * v, mul_ne_zero u0 v0, funext fun i => ?_⟩
    rw [w234091.w228768, w243096, w878830, u1, v1]
    exact mul_mul_mul_comm _ _ _ _
  · rintro _ ⟨p, m, p', m', rfl⟩
    obtain ⟨ζ, z, rfl⟩ := s m
    obtain ⟨ζ', z', rfl⟩ := s' m'
    have e1 : f (Fin.addCases ζ ζ') = ζ := funext fun j => by simp [f]
    have e2 : f' (Fin.addCases ζ ζ') = ζ' := funext fun j => by simp [f']
    exact ⟨Fin.addCases ζ ζ', ⟨e1.symm ▸ z, e2.symm ▸ z'⟩, by simp only [e1, e2]; exact w855738 _ z _ z'⟩
end

def w873598 (Θ : B.P r → α → ℂ) (β : Type) (δ : ℕ) (ε : ℝ) (𝔊 : Set (B.P r)) : Prop := ∃ C : ℝ, ∀ (N : ℕ) (F : Finset (B.P r))
  (l : B.P r → B.L r) (f : β → MvPolynomial α ℂ), 1 ≤ N → (∀ k, ∃ e ≤ δ, (f k).IsHomogeneous e) →
    (∀ p ∈ F, p ∈ 𝔊 ∧ w668408 (l p) p ∧ w117227 (l p) N ∧ ∀ k, eval (Θ p) (f k) = 0) → C * (N : ℝ) ^ ε < F.card →
    ∃ p ∈ F, ∃ p' ∈ F, p ∈ v460018 (l p') p' ∧ ∃ x : ℂ → B.P r, w676963 x ∧ x 0 = p ∧ (∀ t ∈ ball (0 : ℂ) 1, ∀ k, eval (Θ (x t)) (f k) = 0) ∧
      ∀ k, w496948 k p → (∀ t ∈ ball (0 : ℂ) 1, x t ∈ v460018 k p) → w890648 (1 + w457948 (k ⊓ l p') p) fun t => v811181 (x t)
variable {Θ : B.P r → α → ℂ} {δ : ℕ} {ε c : ℝ}
theorem w873598.v738330 {n : Type} [Finite n] {𝔊 : n → Set (B.P r)} (h : ∀ i, w873598 Θ β δ ε (𝔊 i)) {w903369 : Set (B.P r)}
    (hc : ∀ p ∈ w903369, ∃ i, p ∈ 𝔊 i) : w873598 Θ β δ ε w903369 := by
  have := Fintype.ofFinite n
  choose C hC using h
  refine ⟨∑ i, C i, fun N F l f n1 hf hF hc' => ?_⟩
  obtain ⟨i, F', u, v, w⟩ := w228282.N.w546767 C (fun i p => p ∈ 𝔊 i) (fun p m => hc p (hF p m).1) hc'
  obtain ⟨p, m, p', m', k⟩ := hC i N F' l f n1 hf (fun p m => ⟨v p m, (hF p (u m)).2⟩) w
  exact ⟨p, u m, p', u m', k⟩
def w583508 (PP : Finset (w473129 B.D.n)) (c : ℝ) (p : B.P r) : Prop := w228282.w869835 c p.1 ∧ ∃ P ∈ PP, B.D.v035323 P c p.2
variable {B₂ : w892357 (g + g)} (e : Fin B.D.n ⊕ Fin B.D.n ≃ Fin B₂.D.n)
def w403562 (s p : B.P r) : B₂.P (r + r) := (w228578 s.1 p.1, w234091.v780494 e s.2 p.2)
variable {e} [Fintype α] [Fintype β] (a : w481439) (b : w037870) (l1 : w436873) (w079641 : w968803) (hc : 0 < c) (hε : 0 < ε)
include hc hε
theorem w936508 (w085643 : w790361) (cn : w477166) {θ : w295602 B.D.n ℝ → α → ℂ} {𝒯} (hM : 0 < M) (h3 : 3 ∣ M) (hθ : B.D.Base M θ 𝒯) (PP) :
    w873598 (r := r) (w228768 (w228282.co M) θ) β δ ε {p | w583508 PP c p} := by
  choose c' F u v w using fun P => w085643 g r B P c hc
  have := fun P => (v P).to_subtype
  exact w873598.v738330 (fun i : Σ P : PP, F P => show w873598 _ _ _ _ {p | v035323 i.2.1.1 i.2.1.2 (c' i.1) p} from
    cn g r B M δ α β θ 𝒯 _ _ _ ε hM h3 hθ (u _) hε) fun p ⟨m, P, k, m'⟩ => let ⟨q, s, t⟩ := w P p m m'; ⟨⟨⟨P, k⟩, q, s⟩, t⟩
include a b l1 w079641
theorem w431410 {𝔊} (h : w121925 Θ 𝔊) (P : w473129 B.E.n) : w873598 Θ β δ ε {p ∈ 𝔊 | w228282.w869835 c p.1 ∧ B.E.v035323 P c (B.v687841 p)} := by
  obtain ⟨C₁, e, c1, hd⟩ := w869190 (r := r) a b P hc
  obtain ⟨m, hm⟩ : ∃ m, ∀ U (T : w810138.w300491 (g + r)), w228282.w439201 U T < m ∧ w228282.w928543 U T < m := ⟨_ + _ + 1, fun U T =>
    ⟨Nat.lt_succ_of_le ((Submodule.finrank_le _).trans le_self_add), Nat.lt_succ_of_le ((Submodule.finrank_le _).trans le_add_self)⟩⟩
  obtain ⟨C, hC⟩ := w830823.v738330 (fun i : Fin m × Fin m => w361913 (β := β) (δ := δ) a b h
    hc (show 0 < ε / (e + 2 : ℕ) by positivity) (i.1, i.2)) (w903369 := {q | q.1 ∈ 𝔊}) fun q h => ⟨(⟨_, (hm _ _).1⟩, ⟨_, (hm _ _).2⟩), h, rfl⟩
  refine ⟨C * C₁ ^ (ε / (e + 2 : ℕ)), fun N F l f n1 hf hF hcard => ?_⟩
  obtain ⟨_, hp, p', hp', Y, v, q, x, d, r1, r2, w080042, rfl, w773159, w126696, w884570, w597132⟩ := hC ⟨f, hf⟩ (C₁ * N ^ (e + 2)) F l
    (one_le_mul_of_one_le_of_one_le c1 (one_le_pow₀ (Nat.one_le_cast.2 n1))) (fun p m =>
      let ⟨u1, w780697, w991243, u4⟩ := hF p m
      ⟨u1.1, u4, u1.2.1, w780697, hd N _ p n1 u1.2.1 u1.2.2 w780697 w991243⟩) (by
      rwa [Real.mul_rpow (by linarith) (by positivity), ← Real.rpow_natCast N, ← Real.rpow_mul N.cast_nonneg,
        mul_div_cancel₀ _ (by positivity), ← mul_assoc])
  obtain ⟨t1, t2⟩ := w748931 a b l1 w079641 r1 r2 w080042 w773159 w126696 w884570 fun t m => (w597132 t m).2
  exact ⟨_, hp, p', hp', ((((l1 g r B).2 _ _).1 (hF p' hp').2.1).2 _).2 (((((l1 g r B).2 _ _).1 r2).2 _).1 t1), x, w080042, rfl,
    fun t m => (w597132 t m).1, t2⟩
theorem w529914 (w085643 : w790361) (w054659 : w385744) (q : w234091.w028215 e) {θ : w295602 B.D.n ℝ → α → ℂ} {𝒯} (hM : 0 < M) (h3 : 3 ∣ M) (hθ : B.D.Base M θ 𝒯) (PP) :
    w873598 (w228768 (w897044 (w228282.co M)) (w234091.w228768 e θ θ)) β δ ε {z | ∃ s p : B.P r, w583508 PP c s ∧ w583508 PP c p ∧ z = w403562 e s p} := by
  obtain ⟨n, _, 𝔊, g1, g2⟩ := v130188 (g := g) (r := r) a.G.w667821 a.G.w513605 hM hc
  choose n' i' w903369 w731638 w969539 using w885558 b.aut b.w059429 hM b.slice b.w236842 b.w467459 h3 hθ
  choose 𝒞 s1 s2 using fun P => b.w038768 B.D P c hc
  choose Q c' w087246 w105579 using fun P P' => w054659 _ _ _ e q P P' c hc
  choose c₂ F u v w using fun P P' => w085643 _ (r + r) B₂ (Q P P') _ (lt_min hc (w087246 P P'))
  have := fun P => (s1 P).to_subtype
  have := fun P P' => (v P P').to_subtype
  refine w873598.v738330 (fun i : (n × n) × Σ P : PP × PP, ((Σ a : 𝒞 P.1, n' a) × Σ a : 𝒞 P.2, n' a) × F P.1 P.2 =>
    w431410 a b l1 w079641 (u i.2.1.1 i.2.1.2) hε (v769418 b.aut b.w059429 (w901540 (g1 i.1.1) (g1 i.1.2))
      (w458898 q b.aut (w731638 _ i.2.2.1.1.2) (w731638 _ i.2.2.1.2.2)) hc) i.2.2.2.1.1) ?_
  rintro _ ⟨s, p, ⟨m, P, k, t⟩, ⟨m', P', k', t'⟩, rfl⟩
  obtain ⟨⟨i, u1⟩, i₂, w780697⟩ := And.intro (g2 _ m) (g2 _ m')
  obtain ⟨⟨d, w991243, u4⟩, d', w801816, w287050⟩ := And.intro (s2 P _ t) (s2 P' _ t')
  obtain ⟨⟨j, w886201⟩, j', w355283⟩ := And.intro (w969539 d _ u4) (w969539 d' _ w287050)
  have m₂ := ((a.l.w055765 g r g r).1 _ _).2.1 c m m'
  obtain ⟨y, χ, y'⟩ := w105579 P P' _ _ t t'
  have c0 := lt_min hc (w087246 P P')
  obtain ⟨o, w802905, w538570⟩ := w P P' (w403562 e s p) ⟨m₂.1, (a.G.f.w079256 _).2.1 _ _ _ c0 (min_le_left _ _) m₂.2.1, m₂.2.2⟩
    ⟨y, χ, (a.G.f.w032616 _ Unit _ _ χ (w087246 P P') y').1 _ c0 (min_le_right _ _)⟩
  exact ⟨((i, i₂), ⟨(⟨P, k⟩, ⟨P', k'⟩), (⟨⟨d, w991243⟩, j⟩, ⟨⟨d', w801816⟩, j'⟩), ⟨o, w802905⟩⟩), ⟨⟨_, u1, _, w780697, rfl⟩, ⟨_, w886201, _, w355283, rfl⟩, m₂⟩, w538570.1, w538570.2.2⟩
end w175273.J
