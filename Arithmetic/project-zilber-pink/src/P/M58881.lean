import P.M56581
import P.M84164
import P.M77392
import P.M52583
import P.M27638

set_option autoImplicit false
set_option synthInstance.maxSize 9999
set_option synthInstance.maxHeartbeats 400000
noncomputable section
namespace w399838.C.w703395
open Matrix MvPolynomial w581521 w581521.w704916 w581521.w704916.P w399838.K w399838.w060607 w399838.K.P
open w397618 (w534253 w057085 w340002)
open w933418 (v088177 v083616)
open M (w594299 v132643 w758404 w467740 v893965 w273120 w530540)
variable {s : Sc} {i j k R R' N n : ℕ} {α β γ σ : Type} [v405338 ℂ α] [v405338 ℂ β] [v405338 ℂ γ] [Fintype σ] {a : α} {u : β} {c : ℂ}
theorem w504751 (h : w816339 ℂ R a u) (l : R ≤ R') : w816339 ℂ R' a u := fun x => (h x).imp fun _ p => ⟨w172116 p.1 l, p.2⟩
theorem w196287 (h : w816339 ℂ (s.v836415 i) a u) (l : i ≤ j := by omega) : w816339 ℂ (s.v836415 j) a u := w504751 h (s.up l)
theorem w230881 {f : σ → β} (h : ∀ i, w816339 ℂ R a (f i)) : w816339 ℂ R a f := fun x => h x.1 x.2
theorem w572892 {v : γ} (h : w816339 ℂ R a u) (h' : w816339 ℂ R a v) : w816339 ℂ R a (u, v) := Sum.rec h h'
theorem w280071 {G : w427199 N ℂ} (h : ∀ i j, w816339 ℂ R a (G i j)) : w816339 ℂ R a G := fun x => h x.1 x.2.1 x.2.2

variable (r1 : w758404 s.F) (a2 : ∀ x, A 2 x ≤ s.F x)
include r1
theorem v510590 (φ : β → ℂ → ℂ) [h : v921748 ℂ s (fun p : (α × β) × ℂ => φ p.1.2 p.2) j] (hu : w816339 ℂ (s.v836415 k) a u) (e : φ u c = 0)
    (o : ∃ t, φ u t ≠ 0) (l : j ≤ 20 := by decide) (l' : 20 ≤ k := by omega) : w816339 ℂ (s.v836415 (k + 1)) a c := by
  have h' := h.up (l.trans l')
  have c1 := (w219439.v153197 h'.c).le
  rw [s.v639272]
  exact r1 α β _ (s.w774495 k) (w219439.v153197 c1).le (w219439.r c1).le a u c hu (w272860 h'.h e o)
theorem w165243 (φ : β → ℂ) [h : v921748 ℂ s (fun p : (α × β) × ℂ => p.2 - φ p.1.2) j] (hu : w816339 ℂ (s.v836415 k) a u)
    (l : j ≤ 20 := by decide) (l' : 20 ≤ k := by omega) : w816339 ℂ (s.v836415 (k + 1)) a (φ u) :=
  v510590 r1 (fun u t => t - φ u) (h := h) hu (sub_self _) ⟨φ u + 1, by simp⟩ l l'
theorem w269440 [w219439 s (v811181 ℂ α) 1] [w219439 s n 1] {x y z w : ℂ} (o : x * (y * z) ^ n = w) (i : y * z ≠ 0) (hy : w816339 ℂ (s.v836415 k) a y) (hz : w816339 ℂ (s.v836415 k) a z)
    (l : 20 ≤ k) : (w816339 ℂ (s.v836415 k) a w → w816339 ℂ (s.v836415 (k + 1)) a x) ∧ (w816339 ℂ (s.v836415 k) a x → w816339 ℂ (s.v836415 (k + 1)) a w) := by
  have e : (x + 1) * (y * z) ^ n - w ≠ 0 := by rw [add_mul, o, one_mul, add_sub_cancel_left]; exact pow_ne_zero _ i
  refine ⟨fun h => v510590 r1 (fun (u : ℂ × ℂ × ℂ) t => t * (u.2.1 * u.2.2) ^ n - u.1) (w572892 h (w572892 hy hz)) (sub_eq_zero.2 o) ⟨x + 1, e⟩,
    fun h => ?_⟩
  have := w165243 r1 (fun u : ℂ × ℂ × ℂ => u.1 * (u.2.1 * u.2.2) ^ n) (w572892 h (w572892 hy hz))
  rw [← o]
  exact this
include a2
theorem fin (S : β → ℂ → Prop) [h : w673381 w864701 s (fun _ (p : (α × β) × ℂ) => S p.1.2 p.2) j] (hu : w816339 ℂ (s.v836415 k) a u) (e : S u c)
    (o : {t | S u t}.Countable) (l : j ≤ k := by decide) : w816339 ℂ (s.v836415 (k + 2)) a c := by
  have h' := h.up l
  have c1 := (w219439.v153197 h'.c).le
  have w := ((v783589.w180934 (α × β) ℂ _ (s.w774495 k) c1 (w219439.r h'.c).le _ h'.h () (a, u) c e).2 o).1
  have c2 := c1.trans (s.up (j := k + 1))
  rw [s.v639272]
  exact r1 α β _ (s.w774495 _) (w219439.v153197 c2).le (w219439.r c2).le a u c (w196287 hu) (w504751 w ((a2 _).trans (s.v639272 k).ge))
variable [w439279 w864701 s] [w219439 s (v811181 ℂ α) 1] [w219439 s N 0]
theorem w333840 {G Y : w427199 N ℂ} {r v : w295602 N ℂ} (e : r ᵥ* G = v) (y : G * Y = 1) (hG : ∀ i j, w816339 ℂ (s.v836415 30) a (G i j))
    (w573381 : ∀ i, w816339 ℂ (s.v836415 30) a (v i)) (i : Fin N) : w816339 ℂ (s.v836415 32) a (r i) :=
  fin r1 a2 (fun (u : w427199 N ℂ × w295602 N ℂ) t => ∃ r : w295602 N ℂ, r ᵥ* u.1 = u.2 ∧ r i = t) (w572892 (w280071 hG) (w230881 w573381)) ⟨r, e, rfl⟩
    ((Set.countable_singleton (r i)).mono fun t ⟨r', e', q⟩ => q.symm.trans (congrFun (by
      rw [← vecMul_one r', ← vecMul_one r, ← y, ← vecMul_vecMul, ← vecMul_vecMul, e]
      exact congrArg (· ᵥ* Y) e') i))
theorem val {L : w148367 N} [w812906 s L 0] [w219439 s R 0] {Q : MvPolynomial (Fin N) ℤ} (q : w117227 R Q) (o : 1 ≤ R) {cc : Fin N → w427199 N ℂ} {G g : w427199 N ℂ}
    (𝒟 : Finset (w427199 N ℚ)) (d : ∀ h, Lie.v298013 L h → ∃ δ ∈ 𝒟, ∃ k, w582664 (Int.castRingHom ℂ) k Q = MvPolynomial.map (Int.castRingHom ℂ) Q ∧
      h = k * v083616 δ) (w884060 : IsUnit g) (w733344 : ∀ x, g * v654344 cc x = ad L ℂ (g *ᵥ x) * g) (hc : ∀ j i k, w816339 ℂ (s.v836415 60) a (cc j i k))
    (hG : ∀ i j, w816339 ℂ (s.v836415 60) a (G i j)) (e) : w816339 ℂ (s.v836415 62) a ((w582664 (Int.castRingHom ℂ) (g * G) Q).coeff e) := by
  have dg := w063568 ((w206444 (Int.castRingHom ℂ) (g * G) Q).trans q.1)
  have u := (isUnit_iff_isUnit_det _).1 w884060
  by_cases m : e ∈ Set.range (w097175 : w463224 (Fin N) R → _)
  · obtain ⟨m, rfl⟩ := m
    have p : v071449 R (MvPolynomial.map (Int.castRingHom ℂ) Q) := ⟨(Finset.sup_mono (support_map_subset _ Q)).trans q.1,
      fun m => by rw [MvPolynomial.coeff_map]; exact w511838 (q.2 m) o⟩
    have := v921748.w130823 (s := s) p
    refine fin r1 a2 (fun (u : (Fin N → w427199 N ℂ) × w427199 N ℂ) t => ∃ (g : w427199 N ℂ) (f : w463224 (Fin N) R → ℂ), (IsUnit g.det ∧
      ∀ x : w295602 N ℂ, g * ∑ i, x i • u.1 i = ad L ℂ (g *ᵥ x) * g) ∧ (∀ x : w295602 N ℂ, eval x (w855738 f) =
        eval ((g * u.2) *ᵥ x) (MvPolynomial.map (Int.castRingHom ℂ) Q)) ∧ f m = t) (w572892 (w230881 fun j => w280071 (hc j)) (w280071 hG))
      ⟨g, _, ⟨u, w733344⟩, fun x => (congrArg _ dg).trans (w346803 _ _ _ x), rfl⟩
      ((𝒟.finite_toSet.image fun δ => (w582664 (Int.castRingHom ℂ) (v083616 δ * g * G) Q).coeff (w097175 m)).countable.mono ?_)
    rintro _ ⟨g', f, ⟨u', l'⟩, e, rfl⟩
    obtain ⟨δ, p, k, w, t⟩ := d (g' * g⁻¹) ⟨((isUnit_iff_isUnit_det _).2 u').mul (isUnit_nonsing_inv_iff.2 w884060), w972899 u w733344 l'⟩
    refine ⟨δ, p, Eq.trans (congrArg (fun x : MvPolynomial (Fin N) ℂ => x.coeff (w097175 m)) ?_) (w873893 f m)⟩
    refine Eq.trans ?_ (MvPolynomial.funext fun x => (w346803 _ (g' * G) Q x).trans (e x).symm)
    show _ = w582664 _ _ _
    rw [← nonsing_inv_mul_cancel_right _ g' u, t, mul_assoc k, mul_assoc k, w759329 _ k, w, w092143]
  · rw [show (w582664 (Int.castRingHom ℂ) (g * G) Q).coeff e = 0 from (congrArg (fun x : MvPolynomial (Fin N) ℂ => x.coeff e) dg.symm).trans (w137568 _ m)]
    exact w196287 (v510590 r1 (fun (_ : w427199 N ℂ) t => t) (w280071 hG) rfl ⟨1, one_ne_zero⟩)
omit a2 [w439279 w864701 s] in
theorem w162415 [w219439 s n 0] {B : Type} [CommRing B] {P : w544874 B N n} (ok : P.v364617) (ε : B →+* ℂ) {w : Fin N → List (Fin n)} {b : Fin N → Fin n}
    (bs : ∀ i, (w i).length ≤ 2 ∧ P.w324956 (w i) (b i) = Pi.single i 1) (hd : ∀ k i x, w816339 ℂ (s.v836415 k) a (ε x) → w816339 ℂ (s.v836415 (k + 1)) a (ε (P.d i x)))
    (hj : ∀ u e i, u.length ≤ 3 → w816339 ℂ (s.v836415 32) a (ε (P.w324956 u e i)))
    (w475049 : ∀ b j k, (P.l b ᵥ* P.c j) k = ∑ i, (P.l i k * P.w324956 [i] b j - P.l i j * P.w324956 [i] b k)) :
    (∀ i j k, w816339 ℂ (s.v836415 32) a (ε (P.Γ i j k))) ∧ ∀ j i k, w816339 ℂ (s.v836415 37) a (ε (P.c j i k)) := by
  have g : ∀ i j k, w816339 ℂ (s.v836415 32) a (ε (P.Γ i j k)) := fun i j k => by
    have := hj (i :: w j) (b j) k (Nat.succ_le_succ (bs j).1)
    rwa [show P.w324956 (i :: w j) (b j) k = P.d i (P.w324956 (w j) (b j) k) + (P.w324956 (w j) (b j) ᵥ* P.Γ i) k from rfl, (bs j).2, single_one_vecMul,
      Pi.single_apply, apply_ite (P.d i), Derivation.map_one_eq_zero, map_zero, ite_self, zero_add] at this
  have t : ∀ u e j k, w816339 ℂ (s.v836415 (33 + 2 * u.length)) a (ε ((P.w324956 u e ᵥ* P.c j) k)) := fun u e => by
    induction u with
    | nil =>
      intro j k
      have := w165243 r1 (fun u : (w295602 n ℂ × w295602 n ℂ) × w295602 n ℂ × w295602 n ℂ => ∑ i, (u.1.1 i * u.1.2 i - u.2.1 i * u.2.2 i))
        (w572892 (w572892 (w230881 fun i => hj [] i k (by simp)) (w230881 fun i => hj [i] e j (by simp)))
          (w572892 (w230881 fun i => hj [] i j (by simp)) (w230881 fun i => hj [i] e k (by simp))))
      rw [show P.w324956 [] e = P.l e from rfl, w475049]
      simp only [map_sum, map_sub, map_mul]
      exact this
    | cons i u ih =>
      intro j k
      have := w165243 r1 (k := 33 + 2 * u.length + 1) (fun u : ℂ × (w295602 N ℂ × w295602 N ℂ) × w295602 N ℂ × w295602 N ℂ =>
        u.1 + (∑ p, u.2.1.1 p * u.2.1.2 p + ∑ p, u.2.2.1 p * u.2.2.2 p)) (w572892 (hd _ i _ (ih j k))
          (w572892 (w572892 (w230881 fun p => w196287 (ih j p)) (w230881 fun p => w196287 (g i p k)))
            (w572892 (w230881 fun p => w196287 (g i p j)) (w230881 fun p => w196287 (ih p k)))))
      rw [show P.w324956 (i :: u) e = P.d i ∘ P.w324956 u e + P.w324956 u e ᵥ* P.Γ i from rfl, v791119 _ _ _ _ j k (ok.w107538 i j)]
      simp only [map_add, map_sum, map_mul]
      exact this
  refine ⟨g, fun j i k => ?_⟩
  have := t (w i) (b i) j k
  have l := (bs i).1
  rw [(bs i).2, single_one_vecMul] at this
  exact w196287 this
end w399838.C.w703395
