# Entry points for the Lean-native OSR core.

export PATH := env_var('HOME') + "/.elan/bin:" + env_var('PATH')

# Fetch pinned dependencies and the prebuilt Mathlib cache.
setup:
	lake exe cache get

# Compile the registry, the rules and their proofs (kernel-checked).
build:
	lake build

# Run the test library (#guard checks and examples).
test:
	lake build OSRTest

# Build the documentation and LLM text exports under docs/build/.
doc:
	julia --project=docs -e 'using Pkg; Pkg.instantiate(); include("docs/make.jl")'

# Replay each compiled module in the kernel with leanchecker.  Each replay loads
# Mathlib (about 3 GB of memory), so replays run one at a time unless
# OSR_CHECK_JOBS asks for more in parallel; any failure fails the recipe.
check:
	printf '%s\n' OSR.Registry OSR.LogicOps OSR.Expr OSR.Interp OSR.Rule OSR.Rewrite OSR.Termination OSR.Semantics OSR.OMObject OSR.Catalog OSR.Trigonometry OSR.Algebra OSR.LogicCore OSR.Logic OSR.Decide OSR.Calculus OSR.IntegrationRec OSR.IntegrationRec2 OSR.IntegrationRec3 OSR.IntegrationRec4 OSR.IntegrationRec5 OSR.IntegrationRec6 OSR.IntegrationRec7 OSR.IntegrationRec8 OSR.IntegrationRec9 OSR.IntegrationRec10 OSR.IntegrationRec11 OSR.IntegrationRec12 OSR.IntegrationRec13 OSR.IntegrationRec14 OSR.IntegrationRec15 OSR.IntegrationRec16 OSR.IntegrationRec17 OSR.IntegrationRec18 OSR.IntegrationRec19 OSR.IntegrationRec20 OSR.IntegrationRec21 OSR.IntegrationRec22 OSR.IntegrationRec23 OSR.IntegrationRec24 OSR.IntegrationRec25 OSR.IntegrationRec26 OSR.IntegrationRec27 OSR.IntegrationRec28 OSR.IntegrationRec29 OSR.IntegrationRec30 OSR.IntegrationRec31 OSR.IntegrationRec32 OSR.IntegrationRec33 OSR.IntegrationRec34 OSR.IntegrationRec35 OSR.IntegrationRec36 OSR.IntegrationRec37 OSR.IntegrationRec38 OSR.IntegrationRec39 OSR.IntegrationRec40 OSR.IntegrationRec41 OSR.IntegrationRec42 OSR.IntegrationRec43 OSR.IntegrationRec44 OSR.IntegrationRec45 OSR.IntegrationRec46 OSR.IntegrationRec47 OSR.IntegrationRec48 OSR.IntegrationFindings OSR.IntegrationNum1 OSR.IntegrationRec49 OSR.IntegrationRec50 OSR.IntegrationRec51 OSR.IntegrationRec52 OSR.IntegrationRec53 OSR.IntegrationRec54 OSR.IntegrationRec55 OSR.IntegrationRec56 OSR.IntegrationRec57 OSR.IntegrationRec58 OSR.IntegrationRec59 OSR.IntegrationRec60 OSR.IntegrationRec61 OSR.IntegrationRec62 OSR.IntegrationRec63 OSR.IntegrationRec64 OSR.IntegrationRec65 OSR.IntegrationRec66 OSR.IntegrationRec67 OSR.IntegrationRec68 OSR.IntegrationRec69 OSR.IntegrationRec70 OSR.IntegrationRec71 OSR.IntegrationRec72 OSR.IntegrationRec73 OSR.IntegrationRec74 OSR.IntegrationRec75 OSR.IntegrationRec76 OSR.IntegrationRec77 OSR.IntegrationRec78 OSR.IntegrationRec79 OSR.IntegrationRec80 OSR.IntegrationRec81 OSR.IntegrationRec82 OSR.IntegrationRec83 OSR.IntegrationRec84 OSR.IntegrationRec85 OSR.IntegrationRec86 OSR.IntegrationRec87 OSR.IntegrationRec88 OSR.IntegrationRec89 OSR.IntegrationRec90 OSR.IntegrationRec91 OSR.IntegrationRec92 OSR.IntegrationRec93 OSR.IntegrationRec94 OSR.IntegrationRec95 OSR.IntegrationRec96 OSR.IntegrationRec97 OSR.IntegrationRec98 OSR.IntegrationRec99 OSR.IntegrationRec100 OSR.IntegrationRec101 OSR.IntegrationRec102 OSR.IntegrationRec103 OSR.IntegrationRec104 OSR.IntegrationRec105 OSR.IntegrationRec106 OSR.IntegrationRec107 OSR.IntegrationRec108 OSR.IntegrationRec109 OSR.IntegrationRec110 OSR.IntegrationRec111 OSR.IntegrationRec112 OSR.IntegrationRec113 OSR.IntegrationRec114 OSR.IntegrationRec115 OSR.IntegrationRec116 OSR.IntegrationRec117 OSR.IntegrationRec118 OSR.IntegrationRec119 OSR.IntegrationRec120 OSR.IntegrationRec121 OSR.IntegrationRec122 OSR.IntegrationRec123 OSR.IntegrationRec124 OSR.IntegrationRec125 OSR.IntegrationRec126 OSR.IntegrationRec127 OSR.IntegrationRec128 OSR.IntegrationRec129 OSR.IntegrationRec130 OSR.IntegrationRec131 OSR.IntegrationRec132 OSR.IntegrationRec133 OSR.IntegrationRec134 OSR.IntegrationRec135 OSR.IntegrationRec136 OSR.IntegrationRec137 OSR.IntegrationRec138 OSR.IntegrationRec139 OSR.IntegrationRec140 OSR.IntegrationRec141 OSR.IntegrationRec142 OSR.IntegrationRec143 OSR.IntegrationRec144 OSR.IntegrationRec145 OSR.IntegrationRec146 OSR.IntegrationRec147 OSR.IntegrationRec148 OSR.IntegrationRec149 OSR.IntegrationRec150 OSR.IntegrationRec151 OSR.IntegrationRec152 OSR.IntegrationRec153 OSR.IntegrationRec154 OSR.IntegrationRec155 OSR.IntegrationRec156 OSR.IntegrationRec157 OSR.IntegrationRec158 OSR.IntegrationRec159 OSR.IntegrationRec160 OSR.IntegrationRec161 OSR.IntegrationRec162 OSR.IntegrationRec163 OSR.IntegrationRec164 OSR.IntegrationRec165 OSR.IntegrationRec166 OSR.IntegrationRec167 OSR.IntegrationRec168 OSR.IntegrationRec169 OSR.IntegrationRec170 OSR.IntegrationRec171 OSR.IntegrationRec172 OSR.IntegrationRec173 OSR.IntegrationRec174 OSR.IntegrationRec175 OSR.IntegrationRec176 OSR.IntegrationRec177 OSR.IntegrationRec178 OSR.IntegrationRec179 OSR.IntegrationRec180 OSR.IntegrationRec181 OSR.IntegrationRec182 OSR.IntegrationRec183 OSR.IntegrationRec184 OSR.IntegrationRec185 OSR.IntegrationRec186 OSR.IntegrationRec187 OSR.IntegrationRec188 OSR.IntegrationRec189 OSR.IntegrationRec190 OSR.IntegrationRec191 OSR.IntegrationRec192 OSR.IntegrationRec193 OSR.IntegrationRec194 OSR.IntegrationRec195 OSR.IntegrationRec196 OSR.Integration OSR.Export | xargs -P "${OSR_CHECK_JOBS:-1}" -I{} sh -c 'lake env leanchecker {} || exit 255'

	lake env leanchecker OSR.IntegrationRec197
	lake env leanchecker OSR.IntegrationRec198
	lake env leanchecker OSR.IntegrationRec199
	lake env leanchecker OSR.IntegrationRec200
	lake env leanchecker OSR.IntegrationRec201
	lake env leanchecker OSR.IntegrationRec202
	lake env leanchecker OSR.IntegrationRec203
	lake env leanchecker OSR.IntegrationRec204
	lake env leanchecker OSR.IntegrationRec205
	lake env leanchecker OSR.IntegrationRec206
	lake env leanchecker OSR.IntegrationRec207
	lake env leanchecker OSR.IntegrationRec208
	lake env leanchecker OSR.IntegrationRec209
	lake env leanchecker OSR.IntegrationRec210
	lake env leanchecker OSR.IntegrationRec211
	lake env leanchecker OSR.IntegrationRec212
	lake env leanchecker OSR.IntegrationRec213
	lake env leanchecker OSR.IntegrationRec214
	lake env leanchecker OSR.IntegrationRec215
	lake env leanchecker OSR.IntegrationRec216
	lake env leanchecker OSR.IntegrationRec217
	lake env leanchecker OSR.IntegrationRec218
	lake env leanchecker OSR.IntegrationRec219
	lake env leanchecker OSR.IntegrationRec220
	lake env leanchecker OSR.IntegrationRec221
	lake env leanchecker OSR.IntegrationRec222
	lake env leanchecker OSR.IntegrationRec223
	lake env leanchecker OSR.IntegrationRec224
	lake env leanchecker OSR.IntegrationRec225
	lake env leanchecker OSR.IntegrationRec226
	lake env leanchecker OSR.IntegrationRec227
	lake env leanchecker OSR.IntegrationRec228
	lake env leanchecker OSR.IntegrationRec229
	lake env leanchecker OSR.IntegrationRec230
	lake env leanchecker OSR.IntegrationRec231
	lake env leanchecker OSR.IntegrationRec232
	lake env leanchecker OSR.IntegrationRec233
	lake env leanchecker OSR.IntegrationRec234
	lake env leanchecker OSR.IntegrationRec235
	lake env leanchecker OSR.IntegrationRec236
	lake env leanchecker OSR.IntegrationRec237
	lake env leanchecker OSR.IntegrationRec238
	lake env leanchecker OSR.IntegrationRec239
	lake env leanchecker OSR.IntegrationRec240
	lake env leanchecker OSR.IntegrationRec241
	lake env leanchecker OSR.IntegrationRec242
	lake env leanchecker OSR.IntegrationRec243
	lake env leanchecker OSR.IntegrationRec245
	lake env leanchecker OSR.IntegrationRec246
	lake env leanchecker OSR.IntegrationRec247
	lake env leanchecker OSR.IntegrationRec248
	lake env leanchecker OSR.IntegrationRec249
	lake env leanchecker OSR.IntegrationRec250
	lake env leanchecker OSR.IntegrationRec251
	lake env leanchecker OSR.IntegrationRec252
	lake env leanchecker OSR.IntegrationRec253
	lake env leanchecker OSR.IntegrationRec254
	lake env leanchecker OSR.IntegrationRec255
	lake env leanchecker OSR.IntegrationRec256
	lake env leanchecker OSR.IntegrationRec257
	lake env leanchecker OSR.IntegrationRec258
	lake env leanchecker OSR.IntegrationRec259
	lake env leanchecker OSR.IntegrationRec260
	lake env leanchecker OSR.IntegrationRec261
	lake env leanchecker OSR.IntegrationRec262
	lake env leanchecker OSR.IntegrationRec263
	lake env leanchecker OSR.IntegrationRec264
	lake env leanchecker OSR.IntegrationRec265
	lake env leanchecker OSR.IntegrationRec266
	lake env leanchecker OSR.IntegrationRec267
	lake env leanchecker OSR.IntegrationRec268
	lake env leanchecker OSR.IntegrationRec269
	lake env leanchecker OSR.IntegrationRec270
	lake env leanchecker OSR.IntegrationRec271
	lake env leanchecker OSR.IntegrationRec272
	lake env leanchecker OSR.IntegrationRec273
	lake env leanchecker OSR.IntegrationRec274
	lake env leanchecker OSR.IntegrationRec275
	lake env leanchecker OSR.IntegrationRec276
	lake env leanchecker OSR.IntegrationRec277
	lake env leanchecker OSR.IntegrationRec278
	lake env leanchecker OSR.IntegrationRec279
	lake env leanchecker OSR.IntegrationRec280
	lake env leanchecker OSR.IntegrationRec281
	lake env leanchecker OSR.IntegrationRec282
	lake env leanchecker OSR.IntegrationRec283
	lake env leanchecker OSR.IntegrationRec285
	lake env leanchecker OSR.IntegrationRec288
	lake env leanchecker OSR.IntegrationRec289
	lake env leanchecker OSR.IntegrationRec290
	lake env leanchecker OSR.IntegrationRec291
	lake env leanchecker OSR.IntegrationRec293
	lake env leanchecker OSR.IntegrationRec294
	lake env leanchecker OSR.IntegrationRec296
	lake env leanchecker OSR.IntegrationRec297
	lake env leanchecker OSR.IntegrationRec298
	lake env leanchecker OSR.IntegrationRec299
	lake env leanchecker OSR.IntegrationRec300
	lake env leanchecker OSR.IntegrationRec301
	lake env leanchecker OSR.IntegrationRec302
	lake env leanchecker OSR.SymDeriv
	lake env leanchecker OSR.IntegrationRec303
	lake env leanchecker OSR.IntegrationRec304
	lake env leanchecker OSR.IntegrationRec305
	lake env leanchecker OSR.IntegrationRec306
	lake env leanchecker OSR.IntegrationRec307
	lake env leanchecker OSR.IntegrationRec308
	lake env leanchecker OSR.IntegrationRec309
	lake env leanchecker OSR.IntegrationRec310
	lake env leanchecker OSR.ComplexArctan
	lake env leanchecker OSR.RecLin
	lake env leanchecker OSR.IntegrationRec311
	lake env leanchecker OSR.IntegrationRec312
	lake env leanchecker OSR.IntegrationRec313
	lake env leanchecker OSR.IntegrationRec314
	lake env leanchecker OSR.IntegrationRec315
	lake env leanchecker OSR.IntegrationRec316
	lake env leanchecker OSR.TrinomialPrimitive
	lake env leanchecker OSR.IntegrationRec317
	lake env leanchecker OSR.IntegrationRec318
	lake env leanchecker OSR.IntegrationRec319
	lake env leanchecker OSR.IntegrationRec320
	lake env leanchecker OSR.IntegrationRec321
	lake env leanchecker OSR.IntegrationCandidate
	lake env leanchecker OSR.IntegrationAcosh
	lake env leanchecker OSR.IntegrationAtanh
	lake env leanchecker OSR.IntegrationExpPower
	lake env leanchecker OSR.IntegrationRecovered
	lake env leanchecker OSR.IntegrationBounds
	lake env leanchecker OSR.Handoff.Algebraic1135r3
	lake env leanchecker OSR.Handoff.AlgebraicRootRec
	lake env leanchecker OSR.Handoff.AlgebraicRootSplit
	lake env leanchecker OSR.Handoff.BinomialOpen
	lake env leanchecker OSR.Handoff.BinomialPrimitive
	lake env leanchecker OSR.Handoff.BinomialProductRec
	lake env leanchecker OSR.Handoff.Rubi1135Eight
	lake env leanchecker OSR.Handoff.Rubi1135Seven
	lake env leanchecker OSR.Handoff.Rubi1135Six
	lake env leanchecker OSR.Handoff.Rubi1137Fields
	lake env leanchecker OSR.Handoff.Rubi1213Complex
	lake env leanchecker OSR.Handoff.Rubi1233Real
	lake env leanchecker OSR.Handoff.Rubi1235Fields
	lake env leanchecker OSR.Handoff.Rubi133Cubic
	lake env leanchecker OSR.Handoff.RubiDoubleRadical
	lake env leanchecker OSR.Handoff.RubiThreeRoots
	lake env leanchecker OSR.Handoff.RubiTwoPowers
	lake env leanchecker OSR.Handoff.RubiWeightedFields
	lake env leanchecker OSR.Handoff.Trig4110R20
	lake env leanchecker OSR.Handoff.Trig4110R21
	lake env leanchecker OSR.Handoff.Trig4110R29
	lake env leanchecker OSR.Handoff.Trig4110R30
	lake env leanchecker OSR.Handoff.Trig4110Recurrences
	lake env leanchecker OSR.Handoff.Trig4111R13x
	lake env leanchecker OSR.Handoff.Trig4111R14
	lake env leanchecker OSR.Handoff.Trig4112R25
	lake env leanchecker OSR.Handoff.Trig4112R51
	lake env leanchecker OSR.Handoff.Trig4112R52
	lake env leanchecker OSR.Handoff.Trig4121R29
	lake env leanchecker OSR.Handoff.Trig4121R30
	lake env leanchecker OSR.Handoff.Trig4121R59
	lake env leanchecker OSR.Handoff.Trig4123R8
	lake env leanchecker OSR.Handoff.Trig4131Fields
	lake env leanchecker OSR.Handoff.Trig4131R24
	lake env leanchecker OSR.Handoff.Trig4131R34
	lake env leanchecker OSR.Handoff.Trig4131R6
	lake env leanchecker OSR.Handoff.Trig4142Complex
	lake env leanchecker OSR.Handoff.Trig4142Degenerate
	lake env leanchecker OSR.Handoff.Trig4142Primitive
	lake env leanchecker OSR.Handoff.Trig4142Reduction
	lake env leanchecker OSR.Handoff.Trig4142Residual
	lake env leanchecker OSR.Handoff.Trig415R23
	lake env leanchecker OSR.Handoff.Trig415R24
	lake env leanchecker OSR.Handoff.Trig415R29
	lake env leanchecker OSR.Handoff.Trig415R30
	lake env leanchecker OSR.Handoff.Trig415R33
	lake env leanchecker OSR.Handoff.Trig415R34
	lake env leanchecker OSR.Handoff.Trig415R35
	lake env leanchecker OSR.Handoff.Trig415R36
	lake env leanchecker OSR.Handoff.Trig4310R5
	lake env leanchecker OSR.Handoff.Trig4BinomialA
	lake env leanchecker OSR.Handoff.Trig4BinomialB
	lake env leanchecker OSR.Handoff.Trig4BinomialC
	lake env leanchecker OSR.Handoff.Trig4Support
	lake env leanchecker OSR.Handoff.TrigComplexPrimitive
	lake env leanchecker OSR.Handoff.TrigPowerShift
	lake env leanchecker OSR.Handoff.TrigRecThree
	lake env leanchecker OSR.Handoff.Trinomial1232R13
	lake env leanchecker OSR.Handoff.Trinomial1232R16
	lake env leanchecker OSR.Handoff.Trinomial1233R26
	lake env leanchecker OSR.Handoff.Trinomial1234R31
	lake env leanchecker OSR.Handoff.Trinomial1234R32
	lake env leanchecker OSR.Handoff.Trinomial1234R35
	lake env leanchecker OSR.Handoff.Trinomial1234R36
	lake env leanchecker OSR.Handoff.Trinomial1234R37
	lake env leanchecker OSR.Handoff.Trinomial1234R39
	lake env leanchecker OSR.Handoff.TrinomialSupport
	lake env leanchecker OSR.Handoff.WeightedTrinomial

# Audit proofs and export the interchange JSON to `out`.
export out="generated":
	OSR_OUT_DIR={{out}} OSR_SOURCE_DIGEST=$(scripts/source-digest.sh) lake env lean scripts/Export.lean

# Export twice and require byte-identical output.
determinism:
	rm -rf /tmp/osr-a /tmp/osr-b
	just export /tmp/osr-a
	just export /tmp/osr-b
	diff -r /tmp/osr-a /tmp/osr-b

# Validate the generated JSON against the interchange schema.
validate out="generated":
	check-jsonschema --schemafile schemas/ruleset.schema.json {{out}}/trigonometry.osr.json {{out}}/algebra.osr.json {{out}}/logic.osr.json {{out}}/calculus.osr.json {{out}}/integration.osr.json

# Everything CI runs.
ci: build test check export determinism validate
