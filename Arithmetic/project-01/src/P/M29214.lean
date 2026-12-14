import P.M91512
import P.M36425
set_option autoImplicit false

namespace w675311.F
open MvPolynomial w675311.W.w759631
theorem w478014 : w345249 → w992643 := fun o N n K _ _ O _ I w269440 _ w942729 st _ w527557 q G e k _ φ x hx => by
  have p2 : ∀ f, v795985 I f → f ∈ I := fun f m => st.le (show f ∈ v609327 I from m)
  have p1 : I.IsPrime := by
    obtain ⟨P, h2, h3, -⟩ := w942729.integral K (RingHom.id K)
    rw [show (map (RingHom.id K) : v288669 N K →+* v288669 N K) = RingHom.id _ from RingHom.ext map_id, Ideal.map_id] at h3
    exact (Ideal.ext fun f => (h3 f).trans ⟨p2 f, fun hf => v191352.w654590 I hf⟩ : P = I) ▸ h2
  obtain ⟨L, _, ψ, ξ, hξ⟩ : ∃ (L : Type) (_ : Field L) (ψ : K →+* L) (ξ : Fin N → L), ∀ f, eval₂ ψ ξ f = 0 ↔ f ∈ I :=
    ⟨FractionRing (v288669 N K ⧸ I), inferInstance, ((algebraMap (v288669 N K ⧸ I) _).comp (Ideal.Quotient.mk I)).comp C, (algebraMap (v288669 N K ⧸ I) _).comp (Ideal.Quotient.mk I) ∘ X, fun f => by
      rw [← eval₂_comp_left, eval₂_eta, RingHom.comp_apply, map_eq_zero_iff _ (IsFractionRing.injective _ _), Ideal.Quotient.eq_zero_iff_mem]⟩
  obtain ⟨H, h, h1, h2, h3⟩ : ∃ (H : Fin (N - (n + 1)) → v288669 N K) (h : v288669 N K), (∀ t, H t ∈ I) ∧ h ∉ I ∧ ∀ f ∈ I, h * f ∈ gen H := by
    have on : w662836 I ψ ξ := ⟨fun h0 => p1.ne_top ((Ideal.eq_top_iff_one _).2 (p2 1 fun l => ⟨1, (hξ _).1 (by simp [h0])⟩)), fun f => (hξ f).2⟩
    obtain ⟨m, H, e⟩ := Submodule.fg_iff_exists_fin_generating_family.1 (IsNoetherian.noetherian I)
    obtain rfl : gen H = I := e
    have fr : ∀ (k : Type) [Field k] (φ : K →+* k) x, w662836 (gen H) φ x → (∃ (ι : Fin (N - (n + 1)) → Fin m) (κ : _), eval₂ φ x (v015178 H ι κ) ≠ 0) ∧
        ∀ (ι : Fin (N - (n + 1) + 1) → Fin m) (κ : _), eval₂ φ x (v015178 H ι κ) = 0 := fun k _ φ x hx => by
      obtain ⟨w, h1, h2⟩ := w942729.smooth k φ x hx.1 hx.2
      exact ((((o.gen N K _ H).1 k φ x).2 hx).2 n w ⟨h1, h2⟩).2
    obtain ⟨ι, κ, h, h1, h2⟩ := o.w891976 N _ K _ H (fun k _ φ x hx => (fr k φ x hx).1) (fun ι κ => v191352.w654590 _ ((hξ _).1 ((fr L ψ ξ on).2 ι κ))) L ψ ξ on
    exact ⟨H ∘ ι, h, fun t => Ideal.subset_span ⟨ι t, rfl⟩, fun h0 => h2 ((hξ _).2 (Ideal.mul_mem_right _ _ h0)), fun f hf => w456837.w121878 h1 hf⟩
  have w042049 : (gen G).IsPrime := e ▸ Ideal.comap_isPrime _ _
  have mG : ∀ f, f ∈ gen G ↔ map (algebraMap O K) f ∈ I := fun f => e ▸ Iff.rfl
  have w882648 : ∀ j, G j ∈ gen G := fun j => Ideal.subset_span ⟨j, rfl⟩
  rw [← e] at w527557
  obtain ⟨w, w247127, w187560⟩ := w527557 k φ x hx.1 hx.2
  obtain ⟨ι, κ, h0⟩ := ((((o.gen N O _ G).1 k φ x).2 hx).2 n w ⟨w247127, w187560⟩).2.1
  obtain ⟨P, w087246, w105579, w358612⟩ := o.w300677 N _ O k φ (G ∘ ι) κ x (fun j => hx.2 _ (w882648 _)) h0
  obtain ⟨w747348, w583709, -⟩ := (o.gen N O _ (G ∘ ι)).2.2.2 K (algebraMap O K)
  obtain ⟨u, u1, w780697⟩ := swap ψ ξ H (w910061 (algebraMap O K) (G ∘ ι)) h κ (fun t => (hξ _).2 (h1 t)) (fun t => (hξ _).2 ((mG _).1 (w882648 _))) (fun e => h2 ((hξ _).1 e))
    (fun t => h3 _ ((mG _).1 (w882648 _))) fun e => h0 (hx.2 (v015178 (G ∘ ι) id κ) ((mG _).2 (w583709 _ id κ ▸ (hξ _).1 e)))
  obtain ⟨h₀, v, v0, e'⟩ := clear (A := O) (u * h)
  have n0 : h₀ ∉ P := fun m => by
    obtain ⟨g, w586492, g1⟩ := (w358612 _).1 m
    have := (hξ _).2 ((mG _).1 ((w042049.mem_or_mem (Ideal.span_mono (Set.range_comp_subset_range ι G) g1)).resolve_left fun z => w586492 (hx.2 g z)))
    rw [e', eval₂_mul, eval₂_mul, eval₂_C] at this
    exact mul_ne_zero (mul_ne_zero u1 fun e => h2 ((hξ _).1 e)) ((map_ne_zero ψ).2 v0) this
  choose g w586492 g1 using fun j => (w358612 (G j)).1 (by
    obtain ⟨a, a0, a1⟩ := v037707 (K := K) (gen (G ∘ ι)) (h₀ * G j) (by
      rw [← w747348, map_mul, e', mul_right_comm, mul_assoc u]
      exact Ideal.mul_mem_right _ _ (w456837.w121878 w780697 (h3 _ ((mG _).1 (w882648 j)))))
    exact (w087246.mem_or_mem ((w087246.mem_or_mem ((w358612 _).2 ⟨1, by simp, by rwa [one_mul]⟩)).resolve_left fun z => a0 (w105579 a z))).resolve_left n0)
  refine ⟨ι, κ, ∏ j, g j, fun j => Ideal.mem_of_dvd _ (mul_dvd_mul_right (Finset.dvd_prod_of_mem g (Finset.mem_univ j)) _) (g1 j), ?_⟩
  rw [eval₂_mul, eval₂_prod]
  exact mul_ne_zero (Finset.prod_ne_zero_iff.2 fun j _ => w586492 j) h0
end w675311.F
