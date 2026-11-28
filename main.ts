import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';
import { setFlagsFromString } from 'node:v8';
import { decodePng } from './pngcodec.js';
import { squeezePng } from './squeeze.js';

setFlagsFromString('--no-incremental-marking');

const INPUT_DIR = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const OUTPUT_DIR = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';

const ids = readdirSync(INPUT_DIR).sort();
for (let i = 0; i < ids.length; i++) {
  const id = ids[i]!;
  const inputPath = join(INPUT_DIR, id, 'image.png');
  const img = decodePng(new Uint8Array(readFileSync(inputPath)));
  const outPng = squeezePng(img.rgba, img.width, img.height);
  const outDir = join(OUTPUT_DIR, id);
  mkdirSync(outDir, { recursive: true });
  writeFileSync(join(outDir, 'image.png'), outPng);
}
