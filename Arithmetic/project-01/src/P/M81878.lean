import P.M86899
import P.M22110

set_option autoImplicit false
namespace w258468.w654792
open Filter w341306.w618655 w341306.w618655.w534748

theorem v714144 {K L : Type} [Field K] [Field L] (φ : K →+* L) {E b m p c : ℕ} (τ : Fin p → K) (u : Fin c → Fin p → K) (f : K) :
    w859874 E b m (φ ∘ τ) (fun j => φ ∘ u j) (φ f) ↔ w859874 E b m τ u f := by
  have z : ∀ {s : K}, φ s ≠ 0 ↔ s ≠ 0 := map_ne_zero φ
  have w271445 : ∀ (u : Fin p → K) (v : Fin p → Fin p → K), v511422 (φ ∘ u) (fun a i => φ (v a i)) ≠ 0 ↔ v511422 u v ≠ 0 := fun u v => by rw [w707046, z]
  have e : ∀ (u : Fin p → K) (v : Fin p → Fin p → K) k,
      w641148 (v511422 (φ ∘ u) (fun a i => φ (v a i)) ^ m / φ f) (φ ∘ τ) (φ ∘ u) 1 k = φ (w641148 (v511422 u v ^ m / f) τ u 1 k) := fun u v k => by
    rw [w707046, ← map_pow, ← map_div₀, ← w774495, map_one]
  constructor
  · rintro ⟨a1, a2, a3, w560602, h1, h2, h3, v', h4, h5⟩
    choose v w573381 using fun j a i => w640062 φ (u := u j i) ((h4 j).2 i) a
    obtain rfl : (fun j a i => φ (v j a i)) = v' := funext fun j => funext fun a => funext (w573381 j a)
    exact ⟨a1, a2, a3, w560602, (w187008 φ).1 h1, z.1 h2, fun a => z.1 (h3 a), v, fun j => ⟨(w271445 _ _).1 (h4 j).1, fun i => (v485831 φ).1 ((h4 j).2 i)⟩,
      (w511153 φ (fun _ => (map_zero φ).symm) (fun j => e (u j) (v j)) fun _ _ => (map_zero φ).symm).1 h5⟩
  · rintro ⟨a1, a2, a3, w560602, h1, h2, h3, v, h4, h5⟩
    exact ⟨a1, a2, a3, w560602, (w187008 φ).2 h1, z.2 h2, fun a => z.2 (h3 a), fun j a i => φ (v j a i),
      fun j => ⟨(w271445 _ _).2 (h4 j).1, fun i => (v485831 φ).2 ((h4 j).2 i)⟩,
      (w511153 φ (fun _ => (map_zero φ).symm) (fun j => e (u j) (v j)) fun _ _ => (map_zero φ).symm).2 h5⟩

theorem w130539 (grw : w258468.w659161) : w258468.w928547 := by
  intro E Ω _ _ L _ _ φ e
  refine ⟨?_, fun top n => ?_⟩
  · rintro b n ⟨m, p, c, τ', u', f', l, q, h⟩ g
    obtain ⟨f, rfl⟩ := w447429 φ (y := pre e n) q
    choose τ hτ using fun i => w447429 φ (y := pre e n) (h i).1
    choose u hu using fun j i => w447429 φ (y := pre e n) ((h i).2 j)
    obtain rfl : φ ∘ τ = τ' := funext hτ
    obtain rfl : (fun j => φ ∘ u j) = u' := funext fun j => funext (hu j)
    exact g b m p c τ u f ((v714144 φ τ u f).1 l)
  · have ex : ∃ b m p c, ∃ (τ : Fin p → Ω) (u : Fin c → Fin p → Ω) (f : Ω), w859874 (E b) b m τ u f :=
      by_contra fun x => n fun b m p c τ u f l => x ⟨b, m, p, c, τ, u, f, l⟩
    obtain ⟨b, m, p, c, τ, u, f, l⟩ := ex
    have q : ∀ t : Ω, ∀ᶠ n in atTop, w787591 n (pre (φ ∘ e) n) (φ t) := fun t =>
      (((grw Ω Unit (fun _ => 0) t).2 e).1 (top.ge IntermediateField.mem_top)).mono fun n h => (w972899 φ (y := pre e n)).2 h
    refine ⟨b, ?_⟩
    filter_upwards [q f, eventually_all.2 fun i => q (τ i), eventually_all.2 fun i => eventually_all.2 fun j => q (u j i)] with n w087246 w105579 w358612
    exact ⟨m, p, c, φ ∘ τ, fun j => φ ∘ u j, φ f, (v714144 φ τ u f).2 l, w087246, fun i => ⟨w105579 i, w358612 i⟩⟩

end w258468.w654792
