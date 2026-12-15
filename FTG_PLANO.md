# Plano: prova independente de Fisher–Tippett–Gnedenko

**Concluído em 15/12/2026**: `FTGClassification.fisher_tippett_gnedenko` — todo limite não degenerado de
máximos normalizados é `gevCDF μ σ ξ` (a mesma definição de `GEVMaxStable`), sem `sorry`.

Objetivo: provar em Lean, sem importar outras bibliotecas de EVT, que toda lei limite
não degenerada de máximos normalizados é GEV (a menos de transformação afim).

Referências da rota: de Haan & Ferreira (2006), *Extreme Value Theory*, Teorema 1.1.3 e
Lema 1.1.1; Resnick (1987), *Extreme Values, Regular Variation and Point Processes*,
Prop. 0.2–0.3 e Teorema 0.3; Leadbetter, Lindgren & Rootzén (1983), Teorema 1.4.2.

Outras formalizações existentes (para comparação, não usadas como dependência):
- lambdaclass/lean-extremevaluetheory (Lean 4): `IsExtremeValueDistr.classification`.
- Isabelle AFP, M. Hirata (2026): "Extreme_Value_Theory".
- kkytola/ExtremeValueProject (Aalto, em andamento).

## Etapas

| # | Módulo | Conteúdo | Estado |
|---|---|---|---|
| 1 | `FTGAffine` | Unicidade do tipo afim: G(ax+b) = G(cx+d) ⇒ a = c, b = d | **feito** |
| 2 | `FTGTypes` | Convergência de tipos (Khintchine): se F_n(a_n x + b_n) → G e F_n(α_n x + β_n) → G*, ambos não degenerados, então α_n/a_n → A e (β_n − b_n)/a_n → B, com G*(x) = G(Ax + B). Via pseudo-inversas. | **feito** (`FTGQuantile` + `FTGTypes`) |
| 3 | `FTGMaxStable` | Limite de máximos ⇒ max-estável: para todo k, G^k(A_k x + B_k) = G(x). Usa etapa 2 com F^{nk}. | **feito** como caso t = 1/k da etapa 4 |
| 4 | `FTGRealT` | De k inteiro para t > 0 real: G^t(A(t)x + B(t)) = G(x), com A, B mensuráveis/monótonas. Usa etapa 2 com n_t = ⌊nt⌋. | **feito** (α(eᵘ), β(eᵘ) mensuráveis como limites) |
| 5 | `FTGFunctional` | Equações funcionais: A(st) = A(s)A(t) ⇒ A(t) = t^ξ; B satisfaz Cauchy generalizada ⇒ forma de B. Soluções mensuráveis via `AddMonoidHom.continuous_of_measurable` do Mathlib. | **feito** (α = t^c; β = k(t^c − 1) ou k·log t) |
| 6 | `FTGClassification` | Juntando: G é do tipo GEV(ξ). Recíproca já existe em `GEVMaxStable` (GEV é max-estável). | **feito**: `fisher_tippett_gnedenko` |

As etapas 1 e 5 são cálculo real puro; a 2 é o coração técnico (pseudo-inversas e
convergência em pontos de continuidade); 3 e 4 são diretas a partir de 2.

## Convenções

- `IsCDF G`: monótona, contínua à direita, limites 0 em −∞ e 1 em +∞.
- `Nondegenerate G`: existe x com 0 < G(x) < 1.
- Convergência de distribuições: convergência pontual nos pontos de continuidade do limite.

## Pickands–Balkema–de Haan (15/12/2026)

Direção domínio de atração ⇒ excessos GPD, provada em dois módulos:

- `PBdHCore`: forma padronizada. Se F(a_n z + b_n)^n → exp(−(1+ξz)^{−1/ξ}), então
  (1 − F(u + s(u)x))/(1 − F(u)) → (1+ξx)^{−1/ξ}, com s(u) = a_{⌊1/(1−F(u))⌋}, ao longo de
  qualquer filtro com F(u) → 1, F(u) < 1.
- `PBdH`: `pickands_balkema_de_haan`, combinando com `fisher_tippett_gnedenko`: o ξ dos excessos é
  o ξ da GEV, e a escala é σ·a_{⌊1/(1−F(u))⌋}.

`#print axioms` (no fim de `PBdH.lean`): os dois teoremas dependem só de `propext`,
`Classical.choice` e `Quot.sound`.

Falta: a recíproca (excessos GPD ⇒ domínio de atração).
