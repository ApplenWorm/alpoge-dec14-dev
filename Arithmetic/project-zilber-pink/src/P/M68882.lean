import P.M90645
import P.M76348
import P.M71951
import P.M95031

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace w581521.Top.w908312
open Matrix w581521.L w581521.w063846 w581521.w406886 w581521.w234091 w581521.w234091.w475849
open Polynomial (C eval_add eval_mul eval_pow eval_C eval_X eval_ofNat)
attribute [local irreducible] w399838.A w299695.E
theorem w096390 {w608293 : ℕ} (w774495 : w399838.w524132 w608293) (lv : F.w249175) (w599009 : F.w997614) {E : w063846} (z : w399838.w693945.w117227 E w608293) {q : ℕ} (_ : q ≤ w608293) (w293067 : w399838.w764516.w199725 E q) {N₀ : ℕ}
    (_ : N₀ ≤ w399838.A 80 w608293) : ∀ y (A B G H : w508236 E.n) X,
    (∀ U ∈ [A, B, G, H], E.w496948 U y ∧ ∃ N ≤ X + N₀, E.v699124 U N) → E.w496948 ((A ⊔ B ⊔ G) ⊓ H) y →
      ∃ N ≤ (X + 2) ^ w399838.A 95 w608293, E.v699124 ((A ⊔ B ⊔ G) ⊓ H) N := by
  obtain ⟨c, PP, ⟨hc, R⟩, -, h1⟩ := w293067
  obtain ⟨a, _, ha⟩ := w409511 E w608293 w774495 z
  have hk : ∀ X, ((q * (X + N₀) ^ 2 + 2) ^ a + 2) ^ a ≤ (X + 2) ^ w399838.A 95 w608293 := fun X => by repeat' first | exact w399838.w651187.v451973 w774495 | exact w399838.w651187.v083616 (w399838.w693945.v381367 ‹_›) | exact w399838.w651187.v083616 (w399838.w693945.up ‹_›) | exact w399838.w651187.v083616 (w399838.w693945.w220534 w774495 (by decide)) | exact w399838.w693945.v381367 ‹_› | exact w399838.w693945.up ‹_› | exact w399838.w693945.w220534 w774495 (by decide) | with_reducible first | apply w399838.w651187.w342685 w774495 | apply w399838.w651187.w693447 w774495 | apply w399838.w651187.v729306 w774495 | apply w399838.w693945.ad w774495 | apply w399838.w693945.v665522 w774495
  intro y A B G H X h o
  obtain ⟨γ, hγ, P, hP, r⟩ := R y o.1
  have g := (((lv E 3).1 γ).1 hγ).1
  have s : ∀ U ∈ [A, B, G, H], w591806 (U.map (w430843 γ).mulVecLin) (q * (X + N₀) ^ 2) := fun U m => by
    obtain ⟨o, N, b, d⟩ := h U m
    exact mono (w006108.w431768 (h1 P hP).1 _ _ N r (v286093.v159054 lv w599009 g o).1 (v286093.w497516 g d)).1 (by gcongr)
  have w136914 : ∀ x, (w430843 γ⁻¹).mulVecLin ((w430843 γ).mulVecLin x) = x := fun x =>
    (mulVec_mulVec x _ _).trans ((congrArg (· *ᵥ x) (w619373 (R := ℚ) γ).2).trans (one_mulVec x))
  have s' := ((ha _ _ (v479243 (v479243 (s A (by simp)) (s B (by simp))) (s G (by simp)))).2 _ (s H (by simp))).1
  rw [← Submodule.map_sup, ← Submodule.map_sup, ← Submodule.map_inf _ (Function.LeftInverse.injective w136914)] at s'
  obtain ⟨N, nb, w807418⟩ := (ha _ _ s').1 _ (v286093.v159054 lv w599009 g o).1
  have := v286093.w497516 (((lv E 3).1 γ⁻¹).1 (inv_mem hγ)).1 w807418
  rw [← Submodule.map_comp, show (w430843 γ⁻¹).mulVecLin ∘ₗ (w430843 γ).mulVecLin = LinearMap.id from LinearMap.ext w136914,
    Submodule.map_id] at this
  exact ⟨N, nb.trans (hk _), this⟩
theorem w181057 {n : ℕ} : w591806 (⊤ : w508236 n) 1 := fun x _ => by
  rw [pi_eq_sum_univ' x]
  refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨trivial, Pi.single i 1, funext fun j => ?_, fun j => ?_⟩) <;>
    simp only [w684624, Pi.single_apply] <;> split_ifs <;> simp
theorem w542521 {n n' : ℕ} {a : w295602 n ℤ} {a' : w295602 n' ℤ} {Y : ℤ} (h : ∀ i, |a i| ≤ Y) (h' : ∀ i, |a' i| ≤ Y) (i) : |w426023 a a' i| ≤ Y := by
  obtain ⟨i | i, rfl⟩ := (w221971 n n').surjective i <;> rw [w932835]
  exacts [h i, h' i]
theorem w666946 {n X Y : ℕ} {D D' : w063846} {U : w508236 n} (f : w295602 n ℚ →ₗ[ℚ] w295602 D.n ℚ × w295602 D'.n ℚ) (h : w591806 U X) (k : ∀ a : w295602 n ℤ, (∀ i, |a i| ≤ X) →
    ∃ (d : ℚ) (b : w295602 D.n ℤ) (b' : w295602 D'.n ℤ), d ≠ 0 ∧ d • f (w684624 a) = (w684624 b, w684624 b') ∧ (∀ i, |b i| ≤ Y) ∧ ∀ i, |b' i| ≤ Y) :
    w591806 (v424999 (U.map f)) Y := by
  refine Submodule.map_le_iff_le_comap.2 (Submodule.map_le_iff_le_comap.2 (v777704 h fun a u l => ?_))
  obtain ⟨d, b, b', d0, e, v, v'⟩ := k a l
  rw [Submodule.mem_comap, ← Submodule.smul_mem_iff _ d0, e]
  exact Submodule.subset_span ⟨⟨_, e ▸ Submodule.smul_mem _ d (Submodule.mem_map_of_mem u), rfl⟩, w426023 b b', (w939346 b b').symm, w542521 v v'⟩
theorem w443594 {n : ℕ} : w684624 (0 : w295602 n ℤ) = 0 := funext fun _ => Int.cast_zero
theorem v395425 {R : ℕ} {D D' : w063846} (s : w399838.w224615 D R) {α : Matrix (Fin D'.n) (Fin D.n) ℚ} (q : w399838.w599178 R α) {T : w508236 D'.n} (t : w591806 T (w399838.A 9 R)) :
    w591806 (v424999 α.mulVecLin.graph) (w399838.A 40 R) ∧ w591806 (v424999 ((⊥ : w508236 D.n).prod T)) (w399838.A 40 R) ∧
      w591806 (v424999 ((D.w481399 (LinearMap.ker α.mulVecLin)).prod (⊥ : w508236 D'.n))) (w399838.A 40 R) := by
  have w774495 := s.1
  choose β w747348 w583709 using fun i j => w399838.w651187.w029846 (q i j)
  have w085608 : (R.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.2 R.factorial_ne_zero
  have e : ∀ (x : w295602 D.n ℚ) i, x ⬝ᵥ w684624 (β i) = R.factorial * (α *ᵥ x) i := fun x i => by
    simp only [mulVec, dotProduct, w684624, w747348, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  obtain ⟨a, _, ha⟩ := w409511 D R w774495 (w399838.w651187.w385090 s)
  obtain ⟨c, _, hc⟩ := w070517 w774495 s.2.1.1
  have := s.2.1.1
  have : R ≤ R := le_rfl
  rw [LinearMap.graph_eq_range_prod, LinearMap.range_eq_map, ← Submodule.map_inr, ← Submodule.map_inl]
  refine ⟨w666946 _ w181057 fun x l => ⟨_, (R.factorial : ℤ) • x, fun i => x ⬝ᵥ β i, w085608, ?_, fun i => ?_, fun i =>
    (w236842 l (w583709 i)).trans (Int.ofNat_le.2 (by repeat' first | exact w399838.w693945.v381367 ‹_› | exact w399838.w693945.up ‹_› | exact w399838.w693945.w220534 w774495 (by decide) | with_reducible first | apply w399838.w693945.ad w774495 | apply w399838.w693945.v665522 w774495 | apply w399838.w693945.w857491 w774495 | apply w399838.w693945.w249014 w774495))⟩, w666946 _ t fun x l => ⟨1, 0, x, one_ne_zero, by rw [one_smul, w443594]; rfl,
      by simp, fun i => (l i).trans (Int.ofNat_le.2 (w399838.w693945.up le_rfl))⟩, w666946 _ ((ha _ _ (hc _ _ ⟨Set.range β, Set.forall_mem_range.2 w583709,
        fun x => ?_⟩)).2 ⊥ (show (⊥ : w508236 D.n) ≤ _ from bot_le)).2 fun x l => ⟨1, x, 0, one_ne_zero, by rw [one_smul, w443594]; rfl,
          fun i => (l i).trans (Int.ofNat_le.2 (by repeat' first | exact w399838.w693945.v381367 ‹_› | exact w399838.w693945.up ‹_› | exact w399838.w693945.w220534 w774495 (by decide) | with_reducible first | apply w399838.w693945.ad w774495 | apply w399838.w693945.v665522 w774495 | apply w399838.w693945.w857491 w774495 | apply w399838.w693945.w249014 w774495)), by simp⟩⟩
  · exact Prod.ext (funext fun i => by simp [w684624]) (funext fun i => (e (w684624 x) i).symm.trans (by simp [w684624, dotProduct]))
  · rw [Pi.smul_apply, smul_eq_mul, abs_mul, Nat.abs_cast]
    exact (mul_le_of_le_one_right (Nat.cast_nonneg _) (l i)).trans (Int.ofNat_le.2 (by repeat' first | exact w399838.w693945.v381367 ‹_› | exact w399838.w693945.up ‹_› | exact w399838.w693945.w220534 w774495 (by decide) | with_reducible first | apply w399838.w693945.ad w774495 | apply w399838.w693945.v665522 w774495 | apply w399838.w693945.w857491 w774495 | apply w399838.w693945.w249014 w774495))
  · simp only [Set.forall_mem_range, e, mul_eq_zero, w085608, false_or, LinearMap.mem_ker, mulVecLin_apply, funext_iff, Pi.zero_apply]
theorem w030453 (lv : F.w249175) (w599009 : F.w997614) (w125672 : w399838.w651187.w167898) (pd : w399838.w651187.w019768) : w399838.w651187.w091310 := fun D D' α z R s s' sα sz w384715 w293067 => by
  have w605006 := w125672 D' R z s.1 s'.2.1.1 sz w384715.w481399.2
  have w059037 : ∀ x v, α *ᵥ ad D.L ℚ x *ᵥ v = ad D'.L ℚ (α *ᵥ x) *ᵥ α *ᵥ v := fun x v => by
    rw [mulVec_mulVec, w384715.lie, mulVec_mulVec]
  have w407476 : ∀ φ : ℝ →ₗ[ℚ] ℚ, φ ∘ z ∈ D'.v804134 z := w990276.1 (w791294.2 fun _ => And.right)
  have w085426 : ∀ t ∈ D'.v804134 z, ∀ t' ∈ D'.v804134 z, ad D'.L ℚ t *ᵥ t' = 0 := fun t a t' b =>
    w384715.w481399.2.le (Submodule.subset_span ⟨t, a, t', b, rfl⟩)
  have l : D'.v804134 z ≤ D'.w481399 (LinearMap.range α.mulVecLin) := sInf_le ⟨w727087, w609441 (by
    rintro _ ⟨x, rfl⟩
    rw [mulVecLin_apply, ← w506176, mulVec_mulVec, w384715.w481399.1, zero_mulVec])⟩
  have cm : ∀ x, ∀ t ∈ D'.v804134 z, ad D'.L ℚ (α *ᵥ x) *ᵥ t = 0 := fun x t a => w860166.1 (l a) _ ⟨x, rfl⟩
  generalize D'.v804134 z = T at w407476 w085426 cm w605006
  have w583709 : ∀ x x', ∀ t ∈ T, ∀ t' ∈ T, ad D'.L ℚ (α *ᵥ x + t) *ᵥ (α *ᵥ x' + t') = α *ᵥ ad D.L ℚ x *ᵥ x' := fun x x' t a t' b => by
    rw [w512220, add_mulVec, mulVec_add, mulVec_add, cm x t' b, w085426 t a t' b, w605519 t, cm x' t a, w059037, neg_zero, add_zero,
      add_zero, add_zero]
  have w353116 : ∀ (φ : ℝ →ₗ[ℚ] ℚ) y, φ ∘ (w343542 α *ᵥ y + z) = α *ᵥ (φ ∘ y) + φ ∘ z := fun φ y => by
    rw [← w717446]; exact funext fun _ => φ.map_add _ _
  let K := LinearMap.ker α.mulVecLin
  have w752815 : ∀ y ∈ D.X, D.w668408 (D.w481399 K) y := fun y h => ⟨h, w727087, w609441 fun x hx => w384715.ker x hx y h⟩
  have no : ∀ y ∈ D.X, (w184345 D D').w496948 (v424999 α.mulVecLin.graph) (w426023 y (w343542 α *ᵥ y + z)) ∧
      (w184345 D D').w496948 (v424999 ((⊥ : w508236 D.n).prod T)) (w426023 y (w343542 α *ᵥ y + z)) ∧
      (w184345 D D').w496948 (v424999 ((D.w481399 K).prod (⊥ : w508236 D'.n))) (w426023 y (w343542 α *ᵥ y + z)) := fun y h => by
    have h' := w384715.mem y h
    refine ⟨w468080 h h' (fun p a q b => ?_) fun q b φ => ?_, w770560 (v286093.w536226 h) (w842896.2 ⟨h', fun t a t' b => ?_,
      fun t a φ => ?_⟩), w770560 (w115923 (w752815 y h)) (v286093.w536226 h')⟩
    · rw [LinearMap.mem_graph_iff] at a b ⊢
      rw [a, b]; exact (w059037 _ _).symm
    · rw [LinearMap.mem_graph_iff] at b ⊢
      rw [b, w353116]; simpa only [add_zero, mulVecLin_apply] using w583709 (φ ∘ y) q.1 _ (w407476 φ) 0 T.zero_mem
    · rw [w085426 t a t' b]; exact zero_mem _
    · rw [w353116, w512220, add_mulVec, cm _ t a, w085426 _ (w407476 φ) t a, add_zero]; exact zero_mem _
  obtain ⟨n1, w570428, w074350⟩ := no _ (mem_connectedComponentIn D.mem)
  have sp := pd D D' R s s'
  have w774495 := sp.1
  obtain ⟨a, _, ha⟩ := w409511 _ _ w774495 (w399838.w651187.w385090 sp)
  obtain ⟨t1, t2, w823203⟩ := v395425 s sα w605006
  have : w399838.A 40 R ≤ w399838.A 39 (w399838.A 1 R) := (w399838.w693945.w400815 (j := 39) (k := 1)).ge
  have u : (w399838.A 40 R + 2) ^ a ≤ w399838.A 50 (w399838.A 1 R) := by repeat' first | exact w399838.w693945.v381367 ‹_› | exact w399838.w693945.up ‹_› | exact w399838.w693945.w220534 w774495 (by decide) | with_reducible first | apply w399838.w693945.ad w774495 | apply w399838.w693945.v665522 w774495 | apply w399838.w693945.w857491 w774495 | apply w399838.w693945.w249014 w774495
  obtain ⟨w966260, w747348, d1⟩ := (ha _ _ t1).1 _ n1
  obtain ⟨N2, w493100, d2⟩ := (ha _ _ t2).1 _ w570428
  obtain ⟨w447294, w462446, d3⟩ := (ha _ _ w823203).1 _ w074350
  have hk := w096390 w774495 lv w599009 (w399838.w651187.w385090 sp) (w399838.w693945.v381367 le_rfl) w293067 (w399838.w693945.up (w399838.w693945.ad w774495 (w399838.w693945.ad w774495 (w747348.trans u) (w493100.trans u)) (w399838.w693945.up (w462446.trans u))))
  clear w747348 w493100 w462446 u ha
  refine ⟨_, (w399838.w693945.w400815 (j := 95) (k := 1)).le.trans (w399838.w693945.w743159 (by decide)), fun y h N' ⟨V, a1, a2, d⟩ => ?_⟩
  obtain ⟨n1, w570428, w074350⟩ := no y h
  let U := D.w481399 K ⊓ (V ⊔ T).comap α.mulVecLin
  have key : ∀ x ∈ U, ∀ x' ∈ U, ∃ u ∈ V, ∃ u' ∈ V, ad D'.L ℚ u *ᵥ u' = α *ᵥ ad D.L ℚ x *ᵥ x' := fun x hx x' hx' => by
    obtain ⟨u, a, t, b, e⟩ := Submodule.mem_sup.1 hx.2
    obtain ⟨u', a', t', b', e'⟩ := Submodule.mem_sup.1 hx'.2
    exact ⟨u, a, u', a', by
      rw [eq_add_neg_of_add_eq e, eq_add_neg_of_add_eq e']; exact w583709 x x' _ (neg_mem b) _ (neg_mem b')⟩
  have w119547 : D.w668408 U y := ⟨h, fun x hx x' hx' => ⟨w727087 x hx.1 x' hx'.1, by
      obtain ⟨u, a, u', a', e⟩ := key x hx x' hx'
      exact Submodule.mem_sup_left (show α *ᵥ _ ∈ V from e ▸ a1.2.1 u a u' a')⟩,
    w990276.2 fun φ => ⟨w990276.1 (w752815 y h).2.2 φ, show α *ᵥ _ ∈ V ⊔ T from eq_sub_of_add_eq (w353116 φ y).symm ▸
      sub_mem (Submodule.mem_sup_left (w990276.1 a1.2.2 φ)) (Submodule.mem_sup_right (w407476 φ))⟩⟩
  have e : (v424999 α.mulVecLin.graph ⊔ v424999 ((⊥ : w508236 D.n).prod V) ⊔ v424999 ((⊥ : w508236 D.n).prod T)) ⊓ v424999 ((D.w481399 K).prod ⊥) =
      v424999 (U.prod ⊥) := by
    rw [w131685, w131685, w980127]
    refine congrArg v424999 (Submodule.ext fun p => ⟨fun ⟨a, b⟩ => ⟨⟨b.1, ?_⟩, b.2⟩, fun ⟨a, b⟩ => ⟨?_, a.1, b⟩⟩)
    · obtain ⟨_, a', t, ht, rfl⟩ := Submodule.mem_sup.1 a
      obtain ⟨g, hg, u, hu, rfl⟩ := Submodule.mem_sup.1 a'
      have : α.mulVecLin (g.1 + u.1 + t.1) = -(u.2 + t.2) := by
        rw [show u.1 = 0 from hu.1, show t.1 = 0 from ht.1, add_zero, add_zero, ← (LinearMap.mem_graph_iff _ _).1 hg,
          eq_neg_iff_add_eq_zero, ← add_assoc]
        exact b.2
      exact show α.mulVecLin (g.1 + u.1 + t.1) ∈ V ⊔ T from this ▸ neg_mem (Submodule.add_mem_sup hu.2 ht.2)
    · obtain ⟨u, hu, t, ht, e⟩ := Submodule.mem_sup.1 a.2
      have : p = (p.1, u + t) + (0, -u) + (0, -t) := Prod.ext (by simp) ((show p.2 = 0 from b).trans (by simp))
      exact this ▸ Submodule.add_mem_sup (Submodule.add_mem_sup ((LinearMap.mem_graph_iff _ _).2 e) ⟨rfl, neg_mem hu⟩)
        ⟨rfl, neg_mem ht⟩
  have o := w770560 (w115923 w119547) (v286093.w536226 a1.1)
  rw [← e] at o
  obtain ⟨N, nb, w807418⟩ := hk _ _ _ _ _ N' (List.forall_mem_cons.2 ⟨⟨n1, w966260, by omega, d1⟩, List.forall_mem_cons.2
    ⟨⟨w770560 (v286093.w536226 h) (w115923 a1), N', by omega, w312644 d⟩, List.forall_mem_cons.2 ⟨⟨w570428, N2, by omega, d2⟩,
      List.forall_mem_singleton.2 ⟨w074350, w447294, by omega, d3⟩⟩⟩⟩) o
  rw [e] at w807418
  refine ⟨N, ⟨U, w119547, fun x hx x' hx' => ?_, w309456 w807418⟩, nb⟩
  obtain ⟨u, a, u', a', e⟩ := key x hx x' hx'
  have l' : D'.v804134 (w343542 α *ᵥ y + z) ≤ (D.v804134 y).map α.mulVecLin ⊔ T := sInf_le ⟨fun p hp q hq => by
      obtain ⟨_, ⟨m, hm, rfl⟩, t, ht, rfl⟩ := Submodule.mem_sup.1 hp
      obtain ⟨_, ⟨m', hm', rfl⟩, t', ht', rfl⟩ := Submodule.mem_sup.1 hq
      exact Submodule.mem_sup_left ⟨_, (w958473 h).2.1 m hm m' hm', (w583709 m m' t ht t' ht').symm⟩,
    w990276.2 fun φ => w353116 φ y ▸ Submodule.add_mem_sup ⟨_, w990276.1 (w958473 h).2.2 φ, rfl⟩ (w407476 φ)⟩
  obtain ⟨_, ⟨m, hm, rfl⟩, t, ht, e'⟩ := Submodule.mem_sup.1 (l' (a2 u a u' a'))
  have c := sub_mem (w727087 x hx.1 x' hx'.1) ((sInf_le (w752815 y h).2 : D.v804134 y ≤ _) hm)
  have f : α *ᵥ (ad D.L ℚ x *ᵥ x' - m) = t := by rw [mulVec_sub, ← e, ← e']; exact add_sub_cancel_left _ _
  rw [show ad D.L ℚ x *ᵥ x' = m from sub_eq_zero.1 ?_]
  · exact hm
  generalize ad D.L ℚ x *ᵥ x' - m = w at c f
  refine v286093.w458269 (U := ⊤) ⟨h, fun _ _ _ _ => trivial, fun _ _ => w889875⟩ trivial fun v _ => ?_
  rw [w891079]
  refine (isNilpotent_trace_of_isNilpotent ⟨2, ext_of_mulVec_single fun i => ?_⟩).eq_zero
  rw [pow_two, zero_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, w605519 w, neg_eq_zero]
  refine w860166.1 c _ (show α *ᵥ _ = 0 from ?_)
  rw [w059037, w605519 w, mulVec_neg, w059037, f, cm _ t ht, neg_zero, mulVec_zero]
end w581521.Top.w908312
namespace w581521.Top.w048735
attribute [local irreducible] w399838.A w299695.E
theorem w919265 : w399838.w651187.w860021 := fun pd w641078 dg F S g nm w409519 re w596958 D R s => by
  obtain ⟨D', α, z, U, w384715, w996693, sα, sz, im⟩ := w409519 D R s
  obtain ⟨a, a1, ha⟩ := w596958 D' U _ w996693
  have s' := w996693.2.2.choose_spec.1.1
  have l := w399838.w651187.w963061 g
  replace s := w399838.w651187.w899648 s (l R)
  replace sz : w399838.w436018 ℝ (F R) z := fun j => sz j.1
  have sp := w399838.w651187.w899648 (pd D D' _ s s') ((w399838.w693945.up le_rfl).trans (g.le _))
  replace s := w399838.w651187.w899648 s (l _)
  replace s' := w399838.w651187.w899648 s' (l _)
  replace sz := w399838.w651187.w763140 sz (l _)
  replace sα := w399838.w651187.w999189 sα (l _)
  have w166225 : w399838.v080436 3 (F (F R)) := ⟨three_pos, dvd_rfl, le_trans (by decide) s.1⟩
  have w774495 : w399838.w524132 (F (F (F R))) := s.1.trans (l _)
  have hb := dg D D' _ _ α z _ w774495 (nm.nm D 3 _ s w166225).r (nm.nm D' 3 _ s' w166225).r (nm.nm D' 3 _ s' w166225).ζ w384715.mem
    (nm.w779923 D D' α z 3 3 _ s s' w166225 w166225 sα sz ⟨w384715.lie, w384715.w481399, w384715.mem⟩)
  obtain ⟨c, _, hc⟩ := w641078 D D' α z _ (w399838.w651187.w899648 s (l _)) (w399838.w651187.w899648 s' (l _)) (w399838.w651187.w999189 sα (l _)) (w399838.w651187.w763140 sz (l _)) w384715 (re _ _ _ sp le_rfl)
  replace a1 := a1.trans (l _)
  have : w399838.A 20 (F (F (F R))) ≤ w399838.A 20 (F (F (F R))) := le_rfl
  have o : ((w399838.A 20 (F (F (F R))) + 1) * a + 2) * c ≤ w399838.w733626 F R := w399838.w651187.v651521 g (i := 3) (show _ ≤ w399838.A 120 (F (F (F R))) from by repeat' first | exact w399838.w693945.v381367 ‹_› | exact w399838.w693945.up ‹_› | exact w399838.w693945.w220534 w774495 (by decide) | with_reducible first | apply w399838.w693945.ad w774495 | apply w399838.w693945.v665522 w774495 | apply w399838.w693945.w857491 w774495 | apply w399838.w693945.w249014 w774495)
  generalize w399838.A 20 (F (F (F R))) = b at hb o
  intro y k η i h
  obtain ⟨k', -, d, i', h'⟩ := hb y k η i h
  obtain ⟨N', x', n'⟩ := ha _ (im y i.1) k' _ i' h'
  obtain ⟨N, x, n⟩ := hc y i.1 N' x'
  refine ⟨N, x, ?_⟩
  have e := h.1
  replace d : (Module.finrank ℚ k' : ℝ) ≤ b * Module.finrank ℚ k := by exact_mod_cast d
  replace n : (N : ℝ) ≤ (N' + 2) ^ c := by exact_mod_cast n
  have w277002 : (0 : ℝ) ≤ b := b.cast_nonneg
  have w450000 : (0 : ℝ) ≤ Module.finrank ℚ k := Nat.cast_nonneg _
  have l : (Module.finrank ℚ k' : ℝ) + b * (η + 1) + 2 ≤ (b + 1) * (Module.finrank ℚ k + η + 2) := by nlinarith
  have t : (2 : ℝ) ≤ Module.finrank ℚ k + η + 2 := by linarith
  replace n' := n'.trans (pow_le_pow_left₀ (by positivity) l a)
  generalize (Module.finrank ℚ k : ℝ) + η + 2 = T at t n'
  have u : (b + 1 : ℝ) ≤ T ^ b :=
    le_trans (by exact_mod_cast Nat.lt_two_pow_self (n := b)) (pow_le_pow_left₀ zero_le_two t b)
  have v : (N' : ℝ) ≤ T ^ ((b + 1) * a) := n'.trans (by rw [pow_mul, pow_succ]; gcongr)
  have w : 1 ≤ T ^ ((b + 1) * a) := one_le_pow₀ (by linarith)
  have s : 4 ≤ T ^ 2 := by nlinarith
  refine n.trans (le_trans ?_ (pow_le_pow_right₀ (by linarith) o))
  rw [pow_mul, pow_add]
  exact pow_le_pow_left₀ (by positivity) (by nlinarith) c
end w581521.Top.w048735
namespace w581521.Top.w782741
open Module Matrix w581521.L w581521.w234091 w581521.w234091.w566471
attribute [local irreducible] w399838.A w299695.E
theorem w251442 {D D' : w063846} {α} (h : D.Hom D' α) : w399838.w271790 D D' α 0 :=
  have l : D'.v804134 0 ≤ ⊥ := sInf_le ⟨(v286093.w536226 (mem_connectedComponentIn D'.mem)).2.1, zero_mem _⟩
  ⟨h.1, ⟨by rw [w611040, Matrix.zero_mul], w183834.2 (l.trans bot_le)⟩, fun y hy => by rw [add_zero]; exact h.2 y hy⟩
theorem w566648 {n R : ℕ} (b : w399838.w524132 R) : w399838.w436018 ℝ R (0 : w295602 n ℝ) := fun _ => w399838.w060607.w031921 (le_trans (by decide) b)
theorem w033987 : w399838.w651187.w091749 := by
  intro dg F S g nm D D' α R s s' q h
  have w166225 : w399838.v080436 3 R := ⟨three_pos, dvd_rfl, le_trans (by decide) s.1⟩
  have w774495 : w399838.w524132 (F R) := s.1.trans (w399838.w651187.w963061 g _)
  have hc := dg D D' _ _ α 0 _ w774495 (nm.nm D 3 _ s w166225).r (nm.nm D' 3 _ s' w166225).r (nm.nm D' 3 _ s' w166225).ζ (w251442 h).mem
    (nm.w779923 D D' α 0 3 3 _ s s' w166225 w166225 q (w566648 s.1) (w251442 h))
  have o : w399838.A 20 (F R) + 1 ≤ w399838.w733626 F R := w399838.w651187.v651521 g (i := 1) (w399838.w693945.ad w774495 (j := 20) le_rfl (w399838.w693945.w220534 w774495 (a := 1) (by decide)))
  generalize w399838.A 20 (F R) = c at hc o
  refine ⟨c + 1, o, fun y k η a b => ?_⟩
  obtain ⟨k', c1, c2, w915672, -, s, s0, w905775⟩ := hc y k η a b
  rw [add_zero] at w915672 w905775
  have h0 := b.1
  have d0 : (0 : ℝ) ≤ finrank ℚ k := Nat.cast_nonneg _
  have e : (c : ℝ) ≤ (finrank ℚ k + η + 2) ^ c :=
    (show (c : ℝ) ≤ 2 ^ c by exact_mod_cast Nat.lt_two_pow_self.le).trans (pow_le_pow_left₀ two_pos.le (by linarith) c)
  exact ⟨k', c1, c2.trans (Nat.mul_le_mul_right _ c.le_succ), w915672, by positivity, s, s0, fun i => ⟨(w905775 i).1, (w905775 i).2.1,
    fun σ => ((w905775 i).2.2 σ).trans (Real.exp_le_exp.2 ((mul_le_mul e (by linarith) (by linarith) (by positivity)).trans_eq
      (pow_succ _ c).symm))⟩⟩
theorem w131579 : w399838.w651187.w372179 := fun cl F S g nm D R s c₀ => by
  have w166225 : w399838.v080436 3 R := ⟨three_pos, dvd_rfl, le_trans (by decide) s.1⟩
  have p : 1 ≤ R := le_trans (by decide) s.1
  have := nm.w779923 D D 1 0 3 3 _ s s w166225 w166225 (fun i j => by
    rw [one_apply]; split_ifs; exacts [by simpa using w399838.w060607.w511838 (K := ℚ) (c := 1) (by simpa) p, w399838.w060607.w031921 p]) (w566648 s.1)
    (w251442 ⟨fun x => by rw [one_mul, mul_one, one_mulVec], fun y h => by rwa [show (1 : w427199 D.n ℚ).map _ = 1 from w261683, one_mulVec]⟩)
  simp only [w261683, one_mulVec, add_zero] at this
  exact (cl D _ _ (s.1.trans (w399838.w651187.w963061 g _)) (nm.nm D 3 _ s w166225).r this c₀).imp fun _ h =>
    ⟨fun P m => w399838.w060607.w172116 (h.1 P m) (w399838.w651187.v651521 g (i := 1) le_rfl), h.2⟩
end w581521.Top.w782741
