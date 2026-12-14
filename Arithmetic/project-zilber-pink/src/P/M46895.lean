import P.M03105
import P.M31649

set_option autoImplicit false
noncomputable section
namespace w581521.w556393.w474055
open Matrix w380013 w380013.w559729 w380013.K w380013.X w570399 IsLocalRing
open Lie (v298013)
open w933418 (w940399 v159054 v083616 Over)
open w476069 (G T)
open Ideal (mem_span_singleton mem_span_singleton_self)
open Ideal.Quotient (mk)

section
variable {p m n l : ℕ} {W A : Type} [CommRing W] [CommRing A] {U V : w798693 p W m} {H : w692049.w555103 n l}
theorem v006164 (w : w371044 p W) (w410163 : w842124) (w694113 : w258687) (el : w760503) {π} (a : w954675 U V π) (w379032 : π.Finite) {𝒪 : Set (V.S →+* W)} {y} (s : y ∈ U.w380327)
    (h : ∀ f, (∀ z ∈ 𝒪, (p : W) ∣ z (π f)) → (p : W) ∣ y f) : ∃ z ∈ V.w380327, z.comp π = y ∧ ∀ f, (∀ z ∈ 𝒪, (p : W) ∣ z f) → (p : W) ∣ z f := by
  algebraize [π]
  have := w.2.2.1.isPrime
  obtain ⟨Q, q, hq, e⟩ := Ideal.exists_ideal_over_prime_of_isIntegral ((w584435 p W).comap y) (⨅ z ∈ 𝒪, (w584435 p W).comap z) fun f k =>
    mem_span_singleton.2 (h f fun z o => mem_span_singleton.1 (Ideal.mem_iInf.1 (Ideal.mem_iInf.1 k z) o))
  obtain ⟨𝔪, w382937, le⟩ := Q.exists_le_maximal hq.ne_top
  obtain ⟨z, sz, rfl⟩ := (w410163 p W m V w).2.2.1 𝔪 w382937
  obtain ⟨z', ⟨u, v⟩, -⟩ := el p _ _ W π w.1 V.pad ((w694113 p W m U w).1 V π a) _ w.2.1.2 (mem_span_singleton_self _) y ((mk _).comp z)
    (RingHom.ext fun f => Ideal.Quotient.eq.2 (by
      have : z (π _) ∈ w584435 p W := le (e.ge (show y (f - U.j (y f)) ∈ w584435 p W by
        rw [map_sub, show y (U.j _) = _ from DFunLike.congr_fun s _]; exact (sub_self (y f)).symm ▸ zero_mem _))
      rwa [map_sub, map_sub, show z (π (U.j _)) = _ from DFunLike.congr_fun ((a.w403562 z).trans sz) _] at this))
  exact ⟨z', (a.w403562 z').symm.trans (v ▸ s), v, fun f k => mem_span_singleton.1 (Ideal.Quotient.eq_zero_iff_mem.1
    ((DFunLike.congr_fun u f).trans (Ideal.Quotient.eq_zero_iff_mem.2 (le (q (Ideal.mem_iInf.2 fun z => Ideal.mem_iInf.2 fun o =>
      mem_span_singleton.2 (k z o)))))))⟩
theorem w481399 (δ : w476069.v011509.w112899 H A) {π g : w427199 n A} (h : ∀ y, Commute π (ad H.L A y)) (m : g ∈ G H ⊤ ⊤) : Commute π g := by
  refine w476069.v011509.w838960 (P := Commute π) (fun u _ => Matrix.ext fun a b => ?_) (fun i _ _ a _ => ((Commute.one_right π).add_right
    ((h _).smul_right a)).add_right (((h _).pow_right 2).smul_right _)) (fun _ _ => Commute.mul_right) m
  rw [w476069.v011509.w150603, mul_diagonal, diagonal_mul, mul_comm]
  by_cases c : H.wt a = H.wt b
  · rw [c]
  obtain ⟨k, c⟩ := Function.ne_iff.1 c
  obtain ⟨y, e⟩ := δ.v668078 (w476069.w390409 (Pi.single k 1))
  have := congrFun₂ (e ▸ h y).eq a b
  simp only [w476069.v201174, mul_diagonal, diagonal_mul, dotProduct_single, mul_one] at this
  rw [(δ.sep a b k (sub_ne_zero.2 c)).mul_right_eq_zero.1 (show _ * π a b = 0 by push_cast; linear_combination -this), mul_zero, mul_zero]
end

variable {D : w063846} {𝒞 : D.v410370} {p : ℕ} [Fact p.Prime] {e : w579524 D 𝒞 p} {L L' M : ℕ} {a : w873598 e L} {c : w873598 e L'} {θ : w427199 D.n ℚ}
  {y : w295602 D.n ℝ} {E : w387038 e}
theorem w385556 {S} (h : w933418.w788159 D e.r 3 S θ) : v747052 D p θ := let ⟨j, h⟩ := h.1
  ⟨_, (((v387606 (p := p)).coprime_iff_not_dvd.2 fun d => e.fix.1 ((d.mul_left 3).trans e.w672876.2.2.1)).symm).pow_left j, h⟩
theorem w019044 (eps : w015664) (ha : a ∈ e.𝒜 L) : ∃ (n : ℕ) (u v : Fin n → a.R), (∀ x : a.R →+* e.w.V, IsUnit (∑ l, x (u l) * x (v l))) ∧
    ∀ x x' y E E', a.w662836 x y E → a.w662836 x' y E' → IsUnit (∑ l, x (u l) * x' (v l)) → x = x' := by
  obtain ⟨i, f, co, -⟩ := e.w369873.fn L a ha
  obtain ⟨h, m, w368920⟩ := e.w369873.eta L a ha i f co
  obtain ⟨n, u, v, s, t⟩ := eps _ _ _ w368920
  choose u' hu using fun l => Ideal.Quotient.mk_surjective (u l)
  choose v' w573381 using fun l => Ideal.Quotient.mk_surjective (v l)
  let r : (a.R →+* e.w.V) → a.R ⧸ w584435 p a.R →+* ResidueField e.w.V := fun x =>
    Ideal.quotientMap _ x (w116545 x (map_natCast x p ▸ w656441 e.toLoc))
  have k : ∀ x x' : a.R →+* e.w.V, residue _ (∑ l, x (u' l) * x' (v' l)) = ∑ l, r x (u l) * r x' (v l) := fun x x' => by
    simp only [map_sum, map_mul, ← hu, ← w573381]; rfl
  refine ⟨n, u', v', fun x => (residue_ne_zero_iff_isUnit _).1 (by
    rw [k]; simp only [← map_mul (r x), ← map_sum (r x)]; rw [s, map_one]; exact one_ne_zero), fun x x' y E E' o o' z => w118672 o' o (fun g => ?_) |>.symm⟩
  have b : Set.EqOn (r x) (r x') (Set.range fun j => mk _ (f j)) := Set.forall_mem_range.2 fun j =>
    congrArg (residue _) (Subtype.ext (((co _ _ _ o).2 j).trans ((co _ _ _ o').2 j).symm))
  exact Ideal.Quotient.eq.1 (sub_eq_zero.1 ((k x x' ▸ z.map (residue _)).mul_right_eq_zero.1 (t _ (r x) (r x') (RingHom.ext fun g =>
    RingHom.eqOn_set_closure (Set.insert_subset (congrArg (fun u : _ˣ => u⁻¹.1) (Units.ext (RingHom.eqOn_set_closure b m) :
      Units.map (r x).toMonoidHom h = Units.map (r x').toMonoidHom h)) b) g.2) (mk _ g))))
variable (a) in
def w161096 (ξ : a.R →+* e.w.V) (θ : w427199 D.n ℚ) : Prop := ∃ ω Γ, IsUnit (ξ ω) ∧ w231902 e.H ⊤ Γ ∧ ∀ x y E, a.w662836 x y E → v159054 θ y = y → IsUnit (x ω) →
  E * v083616 θ = (Γ.map x).map e.w.V.subtype * E
theorem w797105 (g : GL (Fin e.s.N) c.R) {x : c.R →+* e.w.V} {Γ : w427199 e.s.N c.R} (h : (g.1.map x).map e.w.V.subtype * E * v083616 θ =
    (Γ.map x).map e.w.V.subtype * E) : E * v083616 θ = ((g⁻¹.1 * Γ).map x).map e.w.V.subtype * E := by
  rw [Matrix.map_mul, Matrix.map_mul, Matrix.mul_assoc, ← h, Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.map_mul, w137143, w823280,
    Matrix.one_mul]
namespace w261621
variable (κ : w261621 e)
include κ
theorem deep (eps : w015664) (i : w933418.w605271 e.w 𝒞 y) {s : Set (w427199 D.n ℚ)} (f : s.Finite) : (∀ θ ∈ s, v747052 D p θ ∧ v159054 θ y = y) →
    ∃ M, M.Coprime p ∧ ∃ a ∈ e.𝒜 (3 * M), ∃ ξ E, a.w662836 ξ y E ∧ ∀ θ ∈ s, w161096 a ξ θ := by
  induction s, f using Set.Finite.induction_on with
  | empty => exact fun _ => let ⟨a, m, ξ, E, o⟩ := e.w369873.cover 1 y (Nat.coprime_one_left p) i
      ⟨1, Nat.coprime_one_left p, a, m, ξ, E, o, fun _ h => h.elim⟩
  | insert _ _ ih =>
    rw [Set.forall_mem_insert]
    rintro ⟨h, h'⟩
    obtain ⟨M, w335936, a, ha, ξ, E, o, q⟩ := ih h'
    obtain ⟨M', c', c, hc, η, g, η', g', ζ, E', o₁, o₂, rfl, e₂, w138154⟩ := κ.v814383 w335936 ha o h.1 h.2
    have gi := inv_eq_right_inv g.mul_inv ▸ w860305 (w174498 o₁)
    refine ⟨M', c', c, hc, ζ, E', w138154, Set.forall_mem_insert.2 ⟨?_, fun θ m => ?_⟩⟩
    · obtain ⟨n, u, v, s, t⟩ := w019044 eps ha
      have k : ∀ x : c.R →+* e.w.V, x (∑ l, η (u l) * η' (v l)) = ∑ l, x.comp η (u l) * x.comp η' (v l) := by simp
      refine ⟨∑ l, η (u l) * η' (v l), _, by rw [k, e₂]; exact s _, w939312 gi (w174498 o₂), fun x y E o f z => w797105 g ?_⟩
      obtain ⟨E₂, w, w'⟩ := w121208 κ.v371353 w166225 o₂ o
      have r := w463428 κ.v371353 w166225 o₁ o
      rw [f] at w
      rw [t _ _ _ _ _ r w (k x ▸ z)] at r
      rw [← w', w918133 κ.v371353 w166225 w r]
    obtain ⟨ω, Γ, u, b, t⟩ := q θ m
    exact ⟨η ω, _, u, w939312 gi (w939312 (w179757 b η) (w174498 o₁)), fun x y E o f z => w797105 g (by
      rw [t _ _ _ (w463428 κ.v371353 w166225 o₁ o) f z, Matrix.map_mul, Matrix.map_mul, Matrix.mul_assoc]; rfl)⟩
theorem v253188 {w : e.W} (h : IsUnit (e.ι w)) : ¬ (p : e.W) ∣ w := fun d => w656441 e.toLoc (isUnit_of_dvd_unit (w669836 e.ι d) h)
end w261621

end w581521.w556393.w474055
