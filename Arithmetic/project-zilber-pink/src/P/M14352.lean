import P.M34731
import P.M35742
import P.M98585

set_option autoImplicit false
noncomputable section
namespace w581521.w167885.w803503
open Matrix w581521.w933418 w128585 w581521.w397618.w534253 w581521.w397618.w534253.w558391 MvPolynomial w581521.v974137.T
open w397618 (w534253 w057085 Is w954675)
variable {D : w063846} {C : D.v410370} {s : v088177} {K : w559729} {T : w534253} {o : w057085 T D} {m : T.w558391} {ε : m.κ ≃ Fin (C.r 3)} {W : w128585 D C s K}
  {ψ : W.F ≃+* T.F} {i : Fin (C.r 3)} {j M w p : ℕ} {f : T.R} {a : W.F} {x : T.X} {y : w295602 D.n ℝ} {B : Subgroup T.G} {v : v921748 p}

theorem w719578 (o : w057085 T D) (x : T.X) : o.pr x ∈ D.X := o.im.1.le ⟨x, rfl⟩
theorem w782745 (c : ℂˣ) (x : T.X) : o.pr (c • x) = o.pr x := ((o.im.2 x _).2 ⟨c, rfl⟩).symm
theorem w678523 (o : w057085 T D) (x : T.X) : ∃ c : ℂˣ, x = c • o.sec (o.pr x) := (o.im.2 _ _).1 (o.sc _ (w719578 o x)).1
theorem w640040 (x : T.X) : w701186.v749107 (D' := D) o 1 x = o.pr x := w221738 _
theorem w653417 (k : m.κ) (j : ℕ) : T.v593690 j (m.z k ^ j) := by simpa using w524589 (m.w617143 k) j
theorem w395293 (c : ℂˣ) (x : T.X) (k : m.κ) : T.ev (c • x) (m.z k) = c * T.ev x (m.z k) := (m.w617143 k c x).trans (by rw [pow_one])
theorem w418043 (h : w605271 v C y) (n : C.θ 3 y i ≠ 0) (k : ∀ l, C.θ 3 y l / C.θ 3 y i ∈ v.V) : w151962 v C i y := by
  obtain ⟨i', a, n', b, E, c, d⟩ := h
  refine ⟨a, n, k, E, c, fun l q => ?_⟩
  rw [← div_mul_div_cancel₀ n', map_mul, d l q, one_mul]
  exact (w626910 _ (k i')).2 fun r => ((v599491 _).1 r).elim (div_ne_zero n' n) fun z => z (by rw [inv_div]; exact b i)
section
variable (L : w701186.w816164 (D' := D) o 1 M B) (M0 : 0 < M) (wt : v568754.w654877 D M (C.θ M) w)
include L M0 wt
theorem w365014 (fx : f ∈ T.v062926 B) (d : T.v593690 (w * j) f) : ∃ P : MvPolynomial _ ℂ, P.IsHomogeneous (T.k * j) ∧
    ∀ y ∈ D.X, T.ev (o.sec y) f = eval (C.θ M y) P := (wt.2 _ _).1 (by
  rw [mul_left_comm]
  exact (o.w357546 M _ _ M0).2 ⟨1, 1, fun _ => f, fun _ => ⟨d, fun a γ h e => fx a ((L a).2 ⟨γ, h, by simpa using e⟩)⟩, by simp⟩)
theorem w457382 {P : MvPolynomial _ ℂ} (h : P.IsHomogeneous T.k) : ∃ (l : ℕ) (c : Fin l → ℂ) (g : Fin l → T.R),
    (∀ e, g e ∈ T.v062926 B) ∧ ∀ y ∈ D.X, ∀ u : ℂˣ, ∑ e, c e * T.ev (u • o.sec y) (g e) = u ^ w * eval (C.θ M y) P := by
  obtain ⟨l, c, g, a, b⟩ := (o.w357546 M w _ M0).1 (mul_comm w _ ▸ (wt.2 _ fun y => eval (C.θ M y) P).2 ⟨P, h, fun _ _ => rfl⟩)
  refine ⟨l, c, g, fun e r k => ?_, fun y k u => ?_⟩
  · obtain ⟨γ, q, z⟩ := (L r).1 k
    exact (a e).2 r γ q (by simpa using z)
  · rw [b y k, Finset.mul_sum]
    exact Finset.sum_congr rfl fun e _ => (congrArg _ ((a e).1 u _)).trans (mul_left_comm _ _ _)
end
theorem w854316 (ψ : W.F ≃+* T.F) {k : m.κ} (n : m.z k ≠ 0) (d : T.v593690 j f) : ∃ a, T.φ (ψ a) * T.ι (m.z k) ^ j = T.ι f := by
  obtain ⟨b, e⟩ := (T.w101846 _).2 ⟨j, f, _, d, w653417 k j, rfl⟩
  exact ⟨ψ.symm b, by rw [ψ.apply_symm_apply, e, map_pow, div_mul_cancel₀ _ (pow_ne_zero _ ((map_ne_zero_iff _ w644635).2 n))]⟩
theorem v165967 {l N : ℕ} {H : w692049.w555103 s.N l} (A : W.w706838 H N) (j : Fin W.n) : ∃ E ∈ C.𝒯 3,
    ∏ l ∈ insert (W.i j) E, W.f (W.i j) l ≠ 0 ∧ (∏ l ∈ insert (W.i j) E, W.f (W.i j) l)⁻¹ ∈ W.S j := by
  obtain ⟨E, hE, w269440⟩ := A.w984460 j
  have w379032 : ∀ l ∈ insert (W.i j) E, W.f (W.i j) l ≠ 0 ∧ (W.f (W.i j) l)⁻¹ ∈ W.S j := fun l h => by
    obtain ⟨P, z⟩ := w269440 l (Finset.mem_insert.1 h)
    have z : W.h (W.i j) j 1 = W.f (W.i j) l * eval₂ W.κ (W.f (W.i j)) P := by rw [w128585.h, z, eval₂_mul, eval₂_X]; rfl
    have n := mul_ne_zero_iff.1 (z.symm.trans_ne (A.gen j).2.1)
    have := mul_mem (A.w842204.1 le_rfl).2.2 (v132512 A.w011437 (A.w618466 (j := j)) P)
    rw [z, mul_inv, inv_mul_cancel_right₀ n.2] at this
    exact ⟨n.1, this⟩
  exact ⟨E, hE, Finset.prod_ne_zero_iff.2 fun l h => (w379032 l h).1, by
    rw [← Finset.prod_inv_distrib]; exact prod_mem fun l h => (w379032 l h).2⟩
variable (t : w445784 o m ε W ψ)
include t
theorem v957874 (x : T.X) : ∃ c ≠ 0, ∀ k, T.ev x (m.z k) = c * C.θ 3 (o.pr x) (ε k) := by
  obtain ⟨a, h⟩ := t.is.2.1.2
  obtain ⟨c, e⟩ := w678523 o x
  have u : ∀ k, T.ev x (m.z k) = c * a * C.θ 3 (o.pr x) (ε k) := fun k => by rw [mul_assoc, ← h _ (w719578 o x), ← w395293, ← e]
  obtain ⟨q, k, b⟩ := ((m.w715738 _).1 ⟨x, rfl⟩).1
  obtain ⟨l, r⟩ := Finsupp.support_nonempty_iff.2 fun z : q = 0 => m.w872670.1.ne' (by rw [← m.w872670.2 q k, z, map_zero])
  exact ⟨_, left_ne_zero_of_mul (u l ▸ b l r), u⟩
theorem w581240 (x : T.X) : T.ev x (m.z (ε.symm i)) ≠ 0 ↔ C.θ 3 (o.pr x) i ≠ 0 := by
  obtain ⟨c, n, h⟩ := v957874 t x
  simp [h, n]
theorem w447723 (x : T.X) (k : m.κ) : T.ev x (m.z k) / T.ev x (m.z (ε.symm i)) = C.θ 3 (o.pr x) (ε k) / C.θ 3 (o.pr x) i := by
  obtain ⟨c, n, h⟩ := v957874 t x
  rw [h, h, mul_div_mul_left _ _ n, ε.apply_symm_apply]
theorem w246566 (i : Fin (C.r 3)) : T.φ (ψ (W.ζ 1 i)) * T.ι T.ν = T.ι (m.z (ε.symm i)) := by simpa using t.w959335 1 i
theorem w292884 : W.ζ 1 i ≠ 0 ↔ m.z (ε.symm i) ≠ 0 := by
  rw [← map_ne_zero_iff _ (w644635 (T := T)), ← w246566 t]
  simp [T.w450665.1]
theorem w972899 (n : W.ζ 1 i ≠ 0) (g : T.G) (l : Fin (C.r 3)) :
    T.φ (ψ (W.ζ (o.mat g) l / W.ζ 1 i)) * T.ι (m.z (ε.symm i)) = T.ι (T.ρ g⁻¹ (m.z (ε.symm l))) := by
  rw [← t.w959335, ← w246566 t, ← mul_assoc, ← map_mul, ← map_mul, div_mul_cancel₀ _ n]
theorem w122193 {k : m.κ} (d : T.v593690 j f) (e : T.φ (ψ a) * T.ι (m.z k) ^ j = T.ι f) (n : T.ev x (m.z k) ≠ 0) :
    W.w820043 (o.pr x) a (T.ev x f / T.ev x (m.z k) ^ j) :=
  have b : ∀ f, f ∈ T.v062926 ⊥ := fun f g h => by rw [Subgroup.mem_bot.1 h, map_one]; rfl
  (t.ev x a _).2 ⟨j, f, b _, _, b _, d, w653417 k j, by simp [n], by rwa [map_pow], by rw [map_pow, div_mul_cancel₀ _ (pow_ne_zero _ n)]⟩
theorem w644741 (S : Subring T.R) (z : ∀ k, m.z k ∈ S) {E} (h : E ∈ C.𝒯 3) : m.z (ε.symm i) ∈ w385141 S (∏ l ∈ insert i E, m.z (ε.symm l)) ∧
    ∃ c ∈ m.χ, m.v454453 c ∈ w385141 S (∏ l ∈ insert i E, m.z (ε.symm l)) := by
  obtain ⟨n, e, h1, h2, h3⟩ := t.is.1.w644741
  have u : ∀ l ∈ insert i E, m.z (ε.symm l) ∈ w385141 S (∏ l ∈ insert i E, m.z (ε.symm l)) := fun l q =>
    ⟨1, _, prod_mem fun _ _ => z _, (pow_one _).trans (Finset.mul_prod_erase _ _ q).symm⟩
  have u' : ∀ l ∈ insert i E, ∀ r, m.v454453 (.single (e.symm fun _ => l) r) ∈ w385141 S (∏ l ∈ insert i E, m.z (ε.symm l)) := fun l q r => by
    obtain ⟨N, b, c, d⟩ := mul_mem (u i (E.mem_insert_self i)) (pow_mem (u l q) (n + 1))
    rw [show m.v454453 (.single _ r) = _ ^ r from Finsupp.prod_single_index (h := fun i j => m.z i ^ j) (pow_zero _)]
    refine (w385141 S _).pow_mem ⟨N, (∏ r, m.z (ε.symm (e (ε.symm i) r))) * b, mul_mem (prod_mem fun _ _ => z _) c, ?_⟩ r
    rw [d, ← mul_assoc]
    refine congrArg (· * b) (w652441 fun x => ?_)
    obtain ⟨c, -, k⟩ := v957874 t x
    obtain ⟨c', k'⟩ := h1 x
    rw [map_mul, map_mul, k', k' (e.symm _), map_pow, map_prod]
    simp only [k, w221738, Equiv.apply_symm_apply, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    ring
  have ad : ∀ a b, m.v454453 (a + b) = m.v454453 a * m.v454453 b := fun a b => Finsupp.prod_add_index' (fun _ => pow_zero _) fun _ => pow_add _
  refine ⟨u i (E.mem_insert_self i), ∑ l ∈ E, .single (e.symm fun _ => l) 1 + .single (e.symm fun _ => i) (m.e - E.card),
    (h3 _).2 ⟨by simp [h2 E h, -Finsupp.single_tsub], E, h, fun l q => ⟨e.symm fun _ => l, ?_, 0, by simp⟩⟩, ad _ _ ▸ mul_mem (Finset.sum_induction _
      (m.v454453 · ∈ w385141 S _) (fun a b r r' => ad a b ▸ mul_mem r r') (one_mem _) fun l q => u' l (Finset.mem_insert_of_mem q) 1)
        (u' i (E.mem_insert_self i) _)⟩
  rw [Finsupp.mem_support_iff, Finsupp.add_apply, Finsupp.finset_sum_apply, ← Finset.add_sum_erase _ _ q]
  simp
theorem w036767 (lv : w143928 M) (L : w701186.w816164 (D' := D) o 1 M B) {g} (hg : w488775 v C M i g) : ∃ (ι : Type) (_ : Finite ι) (u : ι → T.R),
    (∀ a, u a ∈ T.v062926 B) ∧ w915273 u (m.z (ε.symm i)) fun x => g (o.pr x) := by
  obtain ⟨w, wt⟩ := (C.base M lv.1 lv.2).1.full
  choose r c u fx ev using fun a : Fin (C.r M) × Fin (C.r M) => w457382 (P := X a.2 ^ (T.k - 1) * X a.1) L lv.1 wt (by
    simpa [Nat.sub_add_cancel T.kpos] using ((isHomogeneous_X ℂ a.2).pow (T.k - 1)).mul (isHomogeneous_X ℂ a.1))
  refine ⟨Σ a, Fin (r a), inferInstance, fun a => u a.1 a.2, fun a => fx a.1 a.2, fun x₀ k => ?_⟩
  obtain ⟨d, P, Q, a, a', b, b'⟩ := hg.2 _ (w719578 o x₀) ((w581240 t _).1 k)
  obtain ⟨l₀, z⟩ := Function.ne_iff.1 ((C.base M lv.1 lv.2).1.model.ne _ (w719578 o x₀))
  obtain ⟨Λ, h⟩ : ∃ Λ : _ → MvPolynomial (Σ a, Fin (r a)) ℂ, ∀ x, ∃ e : ℂˣ, ∀ l, aeval (fun a => T.ev x (u a.1 a.2)) (Λ l) =
      e ^ w * C.θ M (o.pr x) l₀ ^ (T.k - 1) * C.θ M (o.pr x) l := ⟨fun l => ∑ e, .C (c (l, l₀) e) * X ⟨(l, l₀), e⟩, fun x =>
    (w678523 o x).imp fun e k l => by simpa [← k, mul_assoc] using ev (l, l₀) _ (w719578 o x) e⟩
  choose e h using h
  refine ⟨aeval Λ P, aeval Λ Q, ?_, fun x k => ?_⟩ <;> simp only [comp_aeval_apply, h]
  · rw [aeval_eq_eval, w443571 a']
    exact mul_ne_zero (pow_ne_zero _ (mul_ne_zero (pow_ne_zero _ (e _).ne_zero) (pow_ne_zero _ z))) b
  · rw [aeval_eq_eval, w443571 a, w443571 a', ← b' _ (w719578 o x) ((w581240 t _).1 k), mul_left_comm]
theorem w642268 (w059037 : w701186.w992922) (h : m.w300491 v.V x) : w605271 v C (o.pr x) := by
  simpa only [w640040] using (((w059037 T D D o 1 C m ⟨1, w150567⟩ t.is.1).2.1 x).2.2.2 p v).1 ⟨1, by rwa [one_smul]⟩
variable (w059037 : w701186.w992922) (w318025 : w262357) {l N : ℕ} {H : w692049.w555103 s.N l} (A : W.w706838 H N)
include w059037 w318025 A
theorem w222038 (v : v921748 p) : w568236 (w022746.w222038 (W := W) (N := N) (v := v)) := fun M i lv b hb => by
  by_cases n : W.ζ 1 i = 0
  · exact ⟨0, ⟨fun _ _ => zero_mem _, fun y h k => (((A.reg y h i).1 k).1 n).elim⟩, fun y h k => (((A.reg y h i).1 k).1 n).elim⟩
  obtain ⟨B, L, q, -⟩ := (w059037 T D D o 1 C m ⟨1, w150567⟩ t.is.1).2.2.2.2 M lv.1 lv.2
  obtain ⟨j, f, hf, d, e⟩ := ((w318025 D C s K T o m ε W ψ l H N t v.V i n b).2.2 M B lv L).1 hb
  have z : ∀ y ∈ D.X, C.θ 3 y i ≠ 0 → T.ev (o.sec y) (m.z (ε.symm i)) ≠ 0 := fun y h k => (w581240 t _).2 (by rwa [(o.sc y h).1])
  refine ⟨fun y => T.ev (o.sec y) f / T.ev (o.sec y) (m.z (ε.symm i)) ^ j, ⟨fun y c => ?_, fun y₀ h k => ?_⟩,
    fun y h k => by simpa only [(o.sc y h).1] using w122193 t d e (z y h k)⟩
  · have := m.w082776 (T.ev ((Units.mk0 _ (z y c.1 c.2.1))⁻¹ • o.sec y) : T.R →+* ℂ) v.V (m.w321603 fun k => by
      rw [w395293, Units.val_inv_eq_inv_val, Units.val_mk0, ← div_eq_inv_mul, w447723 t, (o.sc y c.1).1]; exact c.2.2.1 _) (m.w708764.1 hf).2
    rwa [RingHom.coe_coe, show T.ev _ f = _ * T.ev _ f from d _ _, Units.val_inv_eq_inv_val, inv_pow, ← div_eq_inv_mul] at this
  obtain ⟨w, wt⟩ := (C.base M lv.1 lv.2).1.full
  obtain ⟨w, rfl⟩ := Nat.exists_eq_add_one.2 wt.1
  have w001209 : m.z (ε.symm i) ∈ w409063 B := fun g a => m.w053239 _ g (q.le a)
  obtain ⟨P, a, b⟩ := w365014 (j := j) L lv.1 wt (mul_mem (pow_mem w001209 (w * j)) (m.w708764.1 hf).1) (add_one_mul w j ▸ w288762 (w653417 _ _) d)
  obtain ⟨Q, a', b'⟩ := w365014 (j := j) L lv.1 wt (pow_mem w001209 _) (w653417 _ _)
  refine ⟨_, P, Q, a, a', b' y₀ h ▸ by simp [z y₀ h k], fun y h k => ?_⟩
  have := z y h k
  rw [← b y h, ← b' y h, map_mul, map_pow, map_pow, add_one_mul, pow_add]
  field_simp
theorem w265926 (w208129 : v132643.w329567) (w113447 : v169275.w161820 m v.V p) (up : w938593 m v.V)
    (w368920 : ∀ (M : ℕ) B, M.Coprime p → w701186.w816164 (D' := D) o 1 M B → m.v080436 B → m.w862183 v.V B) :
    w568236 (w022746.w265926 (W := W) (N := N) (v := v)) := fun M j g lv w073250 hg => by
  have n := A.w096560 j
  obtain ⟨B, L, q, -⟩ := (w059037 T D D o 1 C m ⟨1, w150567⟩ t.is.1).2.2.2.2 M lv.1 lv.2
  obtain ⟨ι, _, u, fx, lq⟩ := w036767 t lv L hg
  obtain ⟨E, hE, w379032, w807285⟩ := v165967 A j
  obtain ⟨d₀, c, hc, d₁⟩ := w644741 (i := W.i j) t (m.A v.V ⊤) (m.w643224 _) hE
  have w517678 : T.v593690 (insert (W.i j) E).card (∏ l ∈ insert (W.i j) E, m.z (ε.symm l)) := fun e x => by
    simp only [map_prod, w395293, Finset.prod_mul_distrib, Finset.prod_const]
  obtain ⟨k, r, a, b, hb, e⟩ := v233583 w208129 w113447 q.op q.le (w368920 M B w073250 L q) fx lq (fun e x => by simp [w782745])
    (up _ ((w292884 t).1 n)) (fun x h z => hg.1 _ (w418043 (w642268 t w059037 h)
      ((w581240 t _).1 fun k => by simp [k] at z) fun l => by
        rw [← ε.apply_symm_apply l, ← w447723 t, div_eq_mul_inv]; exact mul_mem (h.1 _) (inv_mem' _ z.not_lt))) hc w517678 d₀ d₁
  choose b' e' using fun l => w854316 ψ ((w292884 t).1 n) (hb l).2
  refine ⟨r, a, fun l => ⟨b' l * _ ^ k, mul_mem (le_sup_right (a := W.S j) (((w318025 D C s K T o m ε W ψ _ H N t v.V _ n _).2.2 M B lv L).2
    ⟨_, _, (hb l).1, (hb l).2, e' l⟩)) (pow_mem (le_sup_left (a := W.S j) w807285) k)⟩, fun y η h => ?_⟩
  obtain ⟨x, rfl⟩ := o.im.1.ge h.v509008
  have le : W.S j ≤ W.L (o.pr x) := le_sup_left.trans h.le
  have z := (w581240 t x).2 (A.w889826 h.v509008 le)
  have u := w122193 t (a := ∏ l ∈ insert (W.i j) E, W.f (W.i j) l) w517678 (by
    rw [map_prod, map_prod, map_prod, ← Finset.prod_const, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun l _ => by simpa [w128585.f] using w972899 t n 1 l) z
  have z' := u.v164908 w379032 (le w807285)
  have w855427 := (div_ne_zero_iff.1 z').1
  refine mul_left_cancel₀ (pow_ne_zero k w855427) ((e x).trans ?_)
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [(h _).v584265 ((w122193 t (hb l).2 (e' l) z).mul ((A.v308409 u z').pow k)), inv_div, div_pow, pow_mul]
  field_simp

end w581521.w167885.w803503
